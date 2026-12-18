import Lib.BDivisor.Galois
import Lib.BDivisor.Volume
import Lib.Birational.Adjunction

/-!
# Weil divisors on a normal projective model

This file represents the Weil divisors on one normal projective model of a function field `K / k` by
b-divisors, that is, by `ℚ`-Cartier divisors on higher models. The field has dimension `n` and,
in the results on divisors, characteristic zero. The model `M` is the normalisation of the image of
the map to `(ℙ¹)^W` given by finitely many generators `W` of `K` (`ProjectiveModel`, in
`Lib.Birational.Adjunction`). The *trace* of
a b-divisor is the Weil divisor formed by its coefficients at the prime divisors of `M`.

For each b-divisor `X` there is a b-divisor `hull X` whose multiples have the same sections as those
of the trace of `X` (`trace_hull`, `sections_le_hull`). This defines the volume of a Weil divisor.
The idea (in the proof of `exists_trace_eq`) is that each Weil divisor with integer coefficients is
the minimum of finitely many Cartier divisors, and that these can be compared at the primes, as `M`
is normal (`le_of_trace_le`). `Lib.BDivisor.LogCanonical` uses the file.

Reference: Hartshorne, Algebraic Geometry, 1977; Fulger, Kollár, Lehmann, Volume and Hilbert
functions of R-divisors, 2016.
-/

open Module Set
open Filter hiding principal

namespace FunctionField

open CartierBDivisor IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
  {A C X Y : CartierBDivisor k K} {U : ValuationSubring K} {f : K}

namespace ProjectiveModel

variable (M : ProjectiveModel k K) [HasDimension k K n]

/-- The trace of a b-divisor on the model: the Weil divisor formed by its coefficients at the prime
divisors of the model, that is, its push-forward to the model. -/
noncomputable def trace : CartierBDivisor k K →ₗ[ℚ] M.primes → ℝ :=
  .funLeft ℚ ℝ (·.1.realValuation k) ∘ₗ (cartierBDivisors k K).subtype

theorem trace_apply (O : M.primes) : M.trace X O = X (O.1.realValuation k) := rfl

@[gcongr] theorem trace_mono (le : X ≤ Y) : M.trace X ≤ M.trace Y := fun _ ↦ le_def.1 le _

/-- The coefficient at `O` of the divisor of `f` is the order of vanishing of `f` along `O`. -/
@[simp] theorem trace_principal (O : M.primes) : M.trace (principal k f) O = ord O.1 f := by
  rw [trace_apply, principal_apply, log_realValuation (M.isDivisorial O).isOver, neg_neg]

/-! ### Weil divisors -/

variable [CharZero k]

instance (O : M.primes) : IsDiscreteValuationRing O.1 :=
  (M.isDivisorial O).isDiscreteValuationRing

/-- A function is regular at all but finitely many prime divisors of the model. -/
theorem eventually_mem (f : K) : ∀ᶠ O : M.primes in cofinite, f ∈ O.1 := by
  -- The primes are places of finitely many curves `K / k(u)`.
  let poles (u : Fin (n - 1) → K) :=
    {O : ValuationSubring K | O.IsOver k ∧ O.valuation.IsGaussFamily k u ∧ f ∉ O}
  have curve (u) : (poles u).Finite := by
    obtain empty | ⟨O, hO, free, pole⟩ := (poles u).eq_empty_or_nonempty
    · simp [empty]
    -- The family `u` is algebraically independent, so `K` is a curve over `F = k(u)`.
    let F := adjoin k (range u)
    obtain ⟨curve : Curve.IsFunctionField F K, -⟩ :=
      exists_place_ring_eq (free.isOver_adjoin hO) (by rintro rfl; simp at pole)
        (free.algebraicIndependent.trdeg_adjoin_le_one
          (trdeg_le_card_add_one HasDimension.trdeg_eq))
    exact (Curve.finite_setOf_valuationSubring_notMem f).subset
      fun _ ⟨hO, free, pole⟩ ↦ ⟨free.isOver_adjoin hO, pole⟩
  have finite : (⋃ u ∈ {u | ∀ i, u i ∈ M.coords}, poles u).Finite :=
    (Finite.pi' fun _ ↦ M.finite).biUnion fun u _ ↦ curve u
  refine eventually_cofinite.2 ((finite.preimage Subtype.val_injective.injOn).subset ?_)
  rintro ⟨O, hO, u, subset, free⟩ pole
  exact mem_biUnion (range_subset_iff.1 subset) ⟨hO.isOver, free, pole⟩

/-- The divisor of poles of `y` misses exactly the primes at which all functions `y i` are
regular. -/
theorem trace_poleDivisor_eq_zero_iff {α : Type} [Fintype α] {y : α → K} {O : M.primes} :
    M.trace (poleDivisor k y) O = 0 ↔ range y ⊆ O.1 := by
  rw [trace_apply, poleDivisor_apply_eq_zero_iff,
    valuationSubring_realValuation (M.isDivisorial O).isOver]

variable (X) in
/-- The trace of a b-divisor has finite support. -/
theorem finite_support_trace : (M.trace X).support.Finite := by
  -- The absolute value of `X` is at most a divisor of poles `(y)`, which misses almost all primes.
  obtain ⟨_, y, le⟩ := |X|.exists_le_poleDivisor
  refine eventually_cofinite.1 ?_
  filter_upwards [eventually_all.2 fun i ↦ M.eventually_mem (y i)] with O regular
  have misses : M.trace (poleDivisor k y) O = 0 :=
    M.trace_poleDivisor_eq_zero_iff.2 (range_subset_iff.2 regular)
  have small : |M.trace X O| ≤ 0 := (M.trace_mono le O).trans_eq misses
  exact abs_nonpos_iff.1 small

/-- The group of the real Weil divisors that have integer coefficients at the primes outside `Δ`.
The smallest subring `⊥` of `ℝ` is `ℤ`. -/
def integralOff (Δ : Set (ValuationSubring K)) : AddSubgroup (M.primes → ℝ) :=
  .pi {O | O.1 ∉ Δ} fun _ ↦ (⊥ : Subring ℝ).toAddSubgroup

omit [CharZero k] in
/-- The trace of a hyperplane divisor has integer coefficients. -/
theorem hyperplaneDivisor_mem_integralOff {Δ : Set (ValuationSubring K)} {α : Type} [Fintype α]
    [Nonempty α] (x : α → K) : M.trace (hyperplaneDivisor k x) ∈ M.integralOff Δ := fun O _ ↦ by
  -- The coefficient is minus the order of a largest coordinate.
  obtain ⟨a, largest⟩ := Finite.exists_max fun a ↦ (O.1.realValuation k).1 (x a)
  simp [trace_apply, hyperplaneDivisor_realValuation (M.isDivisorial O).isOver largest]

/-! ### Cartier divisors -/

/-- The group of the Cartier divisors on the model that have one equation on each chart: at the
valuations with their centre in the chart, `C` agrees with the divisor of a function `f`. Below they
are called Cartier divisors for short. -/
def cartier : AddSubgroup (CartierBDivisor k K) where
  carrier := {C | ∀ U : ValuationSubring K, ∃ f ≠ 0, ∀ v : RealValuation k K,
    M.coords ∩ U ⊆ v.1.valuationSubring → Real.log (v.1 f) = -C v}
  zero_mem' _ := ⟨1, one_ne_zero, by simp⟩
  add_mem' hC hC' U := by
    obtain ⟨f, hf, eq⟩ := hC U
    obtain ⟨f', hf', eq'⟩ := hC' U
    refine ⟨f' * f, mul_ne_zero hf' hf, fun v on ↦ ?_⟩
    simp [Real.log_mul, hf, hf', eq v on, eq' v on]
  neg_mem' hC U := by
    obtain ⟨f, hf, eq⟩ := hC U
    exact ⟨f⁻¹, inv_ne_zero hf, fun v on ↦ by simp [eq v on]⟩

omit [CharZero k] in
theorem principal_mem_cartier (ne : f ≠ 0) : principal k f ∈ M.cartier :=
  fun _ ↦ ⟨f, ne, by simp [principal_apply]⟩

omit [CharZero k] in
/-- The divisor of poles of a coordinate `f` is Cartier: on each chart it has the equation `1` or
`1 / f`. -/
theorem poleDivisor_mem_cartier (hf : f ∈ M.coords) : poleDivisor k ![f] ∈ M.cartier := fun U ↦ by
  by_cases regular : f ∈ U
  · refine ⟨1, one_ne_zero, fun v on ↦ ?_⟩
    have small : v.1 f ≤ 1 := on ⟨hf, regular⟩
    simp [poleDivisor_single_apply, Real.posLog_eq_zero_iff, small]
  have ne : f ≠ 0 := fun zero ↦ regular (by simp [zero])
  refine ⟨f⁻¹, inv_ne_zero ne, fun v on ↦ ?_⟩
  have large : 1 ≤ v.1 f := (v.1.one_le_val_iff ne).2
    (on ⟨M.inv_mem f hf, (U.mem_or_inv_mem f).resolve_left regular⟩)
  simp [poleDivisor_single_apply, Real.posLog_eq_log, large]

/-- If a Cartier divisor is at most another at the primes of the model, then it is so at all
valuations, because the model is normal. -/
theorem le_of_trace_le (hC : C ∈ M.cartier) (hA : A ∈ M.cartier) (le : M.trace C ≤ M.trace A) :
    C ≤ A := fun v ↦ by
  -- The equation `f` of `A - C` on the chart at `v` has no pole at the primes of the chart, hence
  -- none at `v`.
  obtain ⟨f, -, equation⟩ := sub_mem hA hC v.1.valuationSubring
  have regular_iff (w : RealValuation k K)
      (on : M.coords ∩ v.1.valuationSubring ⊆ w.1.valuationSubring) :
      f ∈ w.1.valuationSubring ↔ C w ≤ A w := by
    simp [← NNReal.coe_le_one, ← Real.log_nonpos_iff, equation w on]
  have regular : f ∈ v.1.valuationSubring := by
    by_contra at_v
    obtain ⟨O, on, pole⟩ := M.exists_mem_primes_notMem v.isOver_valuationSubring at_v
    rw [← valuationSubring_realValuation (M.isDivisorial O).isOver] at on pole
    exact pole ((regular_iff _ on).2 (le O))
  exact (regular_iff v inter_subset_right).1 regular

omit [CharZero k] in
/-- If each prime at which the real Weil divisor `σ` is positive lies on an effective Cartier
divisor that misses the prime `O`, then `σ` lies below a Cartier divisor that misses `O`. -/
theorem exists_cartier_zero_and_ge {σ : M.primes → ℝ} (finite : σ.HasFiniteSupport) {O : M.primes}
    (meets : ∀ V, 0 < σ V → ∃ C ∈ M.cartier, 0 ≤ M.trace C ∧ M.trace C O = 0 ∧ M.trace C V ≠ 0) :
    ∃ C ∈ M.cartier, M.trace C O = 0 ∧ σ ≤ M.trace C := by
  -- A large multiple `N V` of the divisor `P V` through `V` is at least `σ` at `V`. Add these up.
  let T := {V | 0 < σ V}
  have : Fintype T := (finite.subset (t := T) fun _ hV ↦ hV.ne').fintype
  choose P hP nonneg misses meets using fun V : T ↦ meets V V.2
  choose N large using fun V : T ↦ Archimedean.arch (σ V) ((nonneg V V).lt_of_ne' (meets V))
  refine ⟨∑ V, N V • P V, sum_mem fun V _ ↦ nsmul_mem (hP V) _, by simp [misses], fun W ↦ ?_⟩
  have terms (V) (_ : V ∈ Finset.univ) : 0 ≤ N V • M.trace (P V) W := nsmul_nonneg (nonneg V W) _
  simp only [map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply]
  obtain nonpos | pos := le_or_gt (σ W) 0
  · exact nonpos.trans (Finset.sum_nonneg terms)
  · exact (large ⟨W, pos⟩).trans (Finset.single_le_sum terms (Finset.mem_univ _))

/-- **Cartier divisors separate primes.** For primes `V ≠ O` of the model, some effective Cartier
divisor passes through `V` and misses `O`. -/
theorem exists_cartier_separating {O V : M.primes} (ne : V ≠ O) :
    ∃ C ∈ M.cartier, 0 ≤ M.trace C ∧ M.trace C O = 0 ∧ M.trace C V ≠ 0 := by
  -- Some `a ∈ O` has a pole at `V`. As `O` is a local ring of the ring `R` of its chart, `a` has a
  -- denominator `s ∈ R` that is a unit at `O`.
  obtain ⟨a, mem, pole⟩ : ∃ a ∈ O.1, a ∉ V.1 := not_subset.1 fun le ↦
    ne (Subtype.ext (O.1.eq_of_le_of_ne_top le (M.isDivisorial V).ne_top).symm)
  let R := integralOver k (M.coords ∩ O.1)
  have subset (W : M.primes) (on : M.coords ∩ O.1 ⊆ W.1) : (R : Set K) ⊆ W.1 :=
    W.1.integralOver_subset (M.isDivisorial W).isOver on
  obtain ⟨s, regular, unit, cleared⟩ : a ∈ localAt R O.1 :=
    (M.coe_localAt_eq O subset_integralOver (subset O inter_subset_right)).ge mem
  have s_ne := O.1.ne_zero_of_valuation_eq_one unit
  -- The poles `P` of `s` and `s a` lie off the chart, where each prime is a pole of a coordinate
  -- `b ∈ O`. So `P` lies below a Cartier divisor `C` that misses `O`.
  let P := poleDivisor k ![s, s * a]
  obtain ⟨C, hC, misses, le⟩ := M.exists_cartier_zero_and_ge (M.finite_support_trace P) (O := O)
    fun W pos ↦ by
      have off_chart : ¬M.coords ∩ O.1 ⊆ W.1 := fun on ↦ pos.ne' <| by
        simp [P, trace_poleDivisor_eq_zero_iff, insert_subset_iff, subset W on regular,
          subset W on cleared]
      obtain ⟨b, ⟨coord, mem⟩, pole⟩ := not_subset.1 off_chart
      exact ⟨poleDivisor k ![b], M.poleDivisor_mem_cartier coord, fun _ ↦ poleDivisor_nonneg _,
        by simpa [trace_poleDivisor_eq_zero_iff] using ⟨mem, pole⟩⟩
  have effective (f) (ne : f ≠ 0) (hf : f ∈ P.sections) : 0 ≤ M.trace (C + principal k f) := by
    grw [map_add, ← le, ← map_add, ← (mem_sections_iff_nonneg ne).1 hf, map_zero]
  refine ⟨C + principal k s, add_mem hC (M.principal_mem_cartier s_ne),
    effective s s_ne (mem_sections_poleDivisor 0), by simp [misses, ord_eq_zero unit],
    fun zero ↦ pole ?_⟩
  -- If `C + div s` missed `V`, then `a` would be regular there, as `C + div (s a)` is effective.
  have a_ne : a ≠ 0 := by rintro rfl; simp at pole
  have order : 0 ≤ M.trace (C + principal k s) V + ord V.1 a := by
    simpa [Valuation.ord_mul, ord, s_ne, a_ne, add_assoc] using
      effective (s * a) (mul_ne_zero s_ne a_ne) (mem_sections_poleDivisor 1) V
  simpa [zero, ord_nonneg_iff] using order

section

variable {σ : M.primes → ℝ} (finite : σ.HasFiniteSupport) (integral : ∀ O, σ O ∈ (⊥ : Subring ℝ))
include finite integral

/-- For each Weil divisor `σ` with integer coefficients and each prime `O`, some Cartier divisor is
at least `σ` and has the coefficient of `σ` at `O`. -/
theorem exists_cartier_eq_and_ge (O : M.primes) :
    ∃ C ∈ M.cartier, M.trace C O = σ O ∧ σ ≤ M.trace C := by
  -- The divisor `P` of a function of order `σ O` has the right coefficient at `O`.
  obtain ⟨P, hP, agrees⟩ : ∃ P ∈ M.cartier, M.trace P O = σ O := by
    obtain ⟨e, he⟩ := Subring.mem_bot.1 (integral O)
    obtain ⟨g, ne, hg⟩ := exists_ord_eq O.1 e
    exact ⟨principal k g, M.principal_mem_cartier ne, by simp [hg, he]⟩
  -- Raise the other coefficients by a divisor `C` that misses `O`.
  obtain ⟨C, hC, misses, le⟩ := M.exists_cartier_zero_and_ge (finite.sub (M.finite_support_trace P))
    (O := O) fun V pos ↦ M.exists_cartier_separating (by rintro rfl; simp [agrees] at pos)
  exact ⟨C + P, add_mem hC hP, by simp [misses, agrees], by simpa using le⟩

/-- Each Weil divisor `σ` with integer coefficients is the trace of a b-divisor `X` such that each
Cartier divisor below a multiple `l σ` on the model is below `l X`. -/
theorem exists_trace_eq : ∃ X, M.trace X = σ ∧
    ∀ l : ℕ, ∀ C ∈ M.cartier, M.trace C ≤ l • σ → C ≤ l • X := by
  obtain _ | ⟨⟨O₀⟩⟩ := isEmpty_or_nonempty M.primes
  · exact ⟨0, Subsingleton.elim .., fun l C hC _ ↦
      M.le_of_trace_le hC (nsmul_mem (zero_mem _) l) isEmptyElim⟩
  -- Let `A O ≥ σ` be Cartier and agree with `σ` at `O`. Then `A O₀` agrees with `σ` off a finite
  -- set `F`. Take the minimum of the `A O` for `O ∈ F`.
  classical
  choose A hA agrees above using M.exists_cartier_eq_and_ge finite integral
  have differs : (σ - M.trace (A O₀)).support.Finite := finite.sub (M.finite_support_trace _)
  let F := insert O₀ differs.toFinset
  have hF : F.Nonempty := Finset.insert_nonempty ..
  refine ⟨F.inf' hF A, ?_, fun l C hC le ↦ ?_⟩
  · -- At each prime one of them agrees with `σ`.
    rw [F.apply_inf'_eq_inf'_comp hF M.trace fun _ _ ↦ funext fun _ ↦ inf_apply _]
    refine le_antisymm (fun V ↦ ?_) (F.le_inf' hF _ fun O _ ↦ above O)
    obtain ⟨O, hO, eq⟩ : ∃ O ∈ F, M.trace (A O) V = σ V := by
      by_cases hV : V ∈ F
      · exact ⟨V, hV, agrees V⟩
      · exact ⟨O₀, by simp [F], by simp_all [F, sub_eq_zero]⟩
    exact (F.inf'_le (M.trace ∘ A) hO V).trans_eq eq
  · -- The divisor `C` is below each `l A O` at the primes, hence everywhere.
    rw [F.apply_inf'_eq_inf'_comp hF (l • ·) fun _ _ ↦ by ext; simp [mul_min_of_nonneg]]
    refine F.le_inf' hF (l • A ·) fun O _ ↦ M.le_of_trace_le hC (nsmul_mem (hA O) l) ?_
    grw [le, above O, map_nsmul]

end

/-- Each Weil divisor with integer coefficients is the trace of a b-divisor. -/
theorem exists_trace_eq_intCast {τ : M.primes → ℤ} (finite : τ.HasFiniteSupport) :
    ∃ X, ∀ O, M.trace X O = τ O :=
  have ⟨X, eq, _⟩ := M.exists_trace_eq (finite.comp Int.cast_zero) (by simp)
  ⟨X, congrFun eq⟩

variable (X Y) in
/-- Fix `N : ℕ`. There is a finite set of b-divisors such that, for every real Weil divisor `x`
between the traces of `X` and `Y`, the rounded divisor `⌈N x⌉ / N` is the trace of one of them. -/
theorem exists_finite_trace_eq_ceil (N : ℕ) : ∃ 𝒯 : Finset (CartierBDivisor k K),
    ∀ x ∈ Icc (M.trace X) (M.trace Y), ∃ s ∈ 𝒯, ∀ O, M.trace s O = ⌈N * x O⌉ / N := by
  -- The numerators lie in the finite interval `I` between those of `X` and `Y`.
  classical
  let round {x : M.primes → ℝ} (finite : x.support.Finite) : M.primes →₀ ℤ :=
    .ofSupportFinite (⌈N * x ·⌉) (finite.subset fun O ↦ mt (by simp +contextual))
  have mono {x y : M.primes → ℝ} (le : x ≤ y) (O) : ⌈N * x O⌉ ≤ ⌈N * y O⌉ := by grw [le O]
  let I := Finset.Icc (round (M.finite_support_trace X)) (round (M.finite_support_trace Y))
  -- Let `s τ` have the trace `τ`. The set consists of the `s τ / N` for `τ ∈ I`.
  choose s eq using fun τ : M.primes →₀ ℤ ↦ M.exists_trace_eq_intCast τ.hasFiniteSupport
  refine ⟨I.image ((N : ℚ)⁻¹ • s ·), fun x ⟨lower, upper⟩ ↦ ?_⟩
  have finite : x.support.Finite := ((M.finite_support_trace X).union
    (M.finite_support_trace Y)).subset fun O ↦ by grind [lower O, upper O]
  have mem : round finite ∈ I := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  refine ⟨_, I.mem_image_of_mem _ mem, fun O ↦ ?_⟩
  simp [eq, Rat.smul_def, round, Finsupp.ofSupportFinite_coe, div_eq_inv_mul]

/-! ### Sections and volumes of Weil divisors -/

variable (X) in
/-- **Weil divisors have hulls.** Some b-divisor `H` has the same trace as `X`, and its multiples
have all the sections of the multiples of this trace: if the trace of `Y` is at most that of `l X`,
then the sections of `Y` are sections of `l H`. -/
theorem exists_hull : ∃ H, M.trace H = M.trace X ∧
    ∀ (l : ℕ) Y, M.trace Y ≤ l • M.trace X → Y.sections ≤ (l • H).sections := by
  -- A multiple `m X` is a difference of hyperplane divisors, so its trace has integer coefficients.
  -- Take the b-divisor `H` for this trace, and divide by `m`.
  obtain ⟨m, hm, _, _, y, x, eq⟩ := X.exists_nsmul_eq_poleDivisor_sub
  have integral : M.trace (m • X) ∈ M.integralOff ∅ := by
    rw [eq, map_sub]
    exact sub_mem (M.hyperplaneDivisor_mem_integralOff _) (M.hyperplaneDivisor_mem_integralOff _)
  obtain ⟨H, same, above⟩ :=
    M.exists_trace_eq (M.finite_support_trace (m • X)) (integral · (notMem_empty _))
  refine ⟨(m : ℚ)⁻¹ • H, by simp [same, ← Nat.cast_smul_eq_nsmul ℚ, hm.ne'], fun l Y le f hf ↦ ?_⟩
  -- For a section `f ≠ 0` of `Y` the Cartier divisor `-div f` is below `Y`.
  obtain rfl | ne := eq_or_ne f 0
  · exact zero_mem _
  rw [mem_sections_iff_nonneg ne, ← neg_le_iff_add_nonneg] at hf ⊢
  have multiple : m • -principal k f ≤ l • H :=
    above l _ (nsmul_mem (neg_mem (M.principal_mem_cartier ne)) m)
      (by grw [map_nsmul, hf, le, map_nsmul, smul_comm])
  simpa [CartierBDivisor.le_def, field, mul_comm] using multiple

variable (X) in
/-- A chosen b-divisor with the same trace as `X` whose multiples have the same sections as the
multiples of this trace, a Weil divisor on the model (`trace_hull`, `sections_le_hull`). It makes
the theory of b-divisors available for Weil divisors that are not `ℚ`-Cartier. -/
noncomputable def hull : CartierBDivisor k K := (M.exists_hull X).choose

@[simp] theorem trace_hull : M.trace (M.hull X) = M.trace X := (M.exists_hull X).choose_spec.1

/-- If the trace of `Y` is at most `l` times that of `X`, then each section of `Y` is a section of
`l` times the hull of `X`. -/
theorem sections_le_hull {l : ℕ} (le : M.trace Y ≤ l • M.trace X) :
    Y.sections ≤ (l • M.hull X).sections :=
  (M.exists_hull X).choose_spec.2 l Y le

/-- A hyperplane divisor whose trace is at most `l` times that of `X` is at most `l` times the hull
of `X`. -/
theorem le_hull {ι : Type} [Fintype ι] {x : ι → K} {l : ℕ}
    (le : M.trace (hyperplaneDivisor k x) ≤ l • M.trace X) :
    hyperplaneDivisor k x ≤ l • M.hull X := by
  replace le := M.sections_le_hull le
  obtain rfl | hx := eq_or_ne x 0
  · simpa [one_mem_sections] using le (x := 1)
  · exact (hyperplaneDivisor_le_iff hx).2 fun a ↦ le (mem_sections_hyperplaneDivisor a)

/-- **Sections on a Galois cover.** Let `E / K` be a finite Galois extension, and fix a prime `O' O`
of `E` above each prime divisor `O` of the model, with the ramification index `e O`. If at each
`O' O` all conjugates of `g` have a pole of order at most `e O` times the coefficient of `X` at `O`,
then `g` is a section of the pull-back of the hull of `X`. -/
theorem mem_sections_pullback_hull {E : Type} [Field E] [Algebra K E] [Algebra k E]
    [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E]
    {O' : M.primes → ValuationSubring E} {e : M.primes → ℕ}
    (above : ∀ O, HasRamificationIndex (O' O) O.1 (e O)) {g : E}
    (le : ∀ O (σ : Gal(E/K)), -ord (O' O) (σ g) / e O ≤ M.trace X O) :
    g ∈ (pullback k E (M.hull X)).sections := by
  -- Let `y` be the family of the `m` conjugates of `g ≠ 0`. The group permutes the rearrangements
  -- `σ y`, which have the hyperplane divisor of `y`. So `m` times it is pulled back from `K`.
  obtain rfl | ne := eq_or_ne g 0
  · exact zero_mem _
  let y (σ : Gal(E/K)) := σ g
  let m := Fintype.card Gal(E/K)
  have same (σ : Gal(E/K)) : hyperplaneDivisor k (σ ∘ y) = hyperplaneDivisor k y :=
    hyperplaneDivisor_congr ((mul_left_surjective σ).range_comp y)
  obtain ⟨_, _, x, eq⟩ : ∃ (β : Type) (_ : Fintype β) (x : β → K),
      pullback k E (hyperplaneDivisor k x) = m • hyperplaneDivisor k y := by
    simpa [same] using exists_pullback_eq_sum_hyperplaneDivisor k (K := K)
      (y := fun σ : Gal(E/K) ↦ σ ∘ y) (by simp [funext_iff, y, ne]) fun _ _ _ ↦ rfl
  have on_model : M.trace (hyperplaneDivisor k x) ≤ m • M.trace X := fun O ↦ by
    -- At `O' O` the coefficient of `[x]` is `m` times the pole of a largest conjugate.
    obtain ⟨σ, largest⟩ := Finite.exists_max fun σ ↦ ((O' O).realValuation k).1 (y σ)
    have on_cover : e O * M.trace (hyperplaneDivisor k x) O = m • -ord (O' O) (y σ) := by
      have hO := M.isDivisorial O
      have hO' := hO.of_liesOver (above O).liesOver
      simpa [eq, hyperplaneDivisor_realValuation hO'.isOver largest] using!
        (pullback_realValuation hO'.isOver hO.isOver (above O).ord_eq (hyperplaneDivisor k x)).symm
    have pos : (0 : ℝ) < e O := mod_cast (above O).pos
    grw [Pi.smul_apply, ← le O σ, ← smul_div_assoc, le_div_iff₀' pos, on_cover]
  have multiple_le : m • hyperplaneDivisor k y ≤ m • pullback k E (M.hull X) := by
    rw [← eq, ← map_nsmul]
    exact pullback_mono (M.le_hull on_model)
  exact sections_mono (by simpa [CartierBDivisor.le_def, m, Fintype.card_pos] using multiple_le)
    (mem_sections_hyperplaneDivisor (x := y) 1)

variable (X) in
/-- The volume of the trace of `X`, as a Weil divisor `D` on the model: the limit of
`n! h⁰(t D) / tⁿ` in dimension `n`. It is defined as the volume of the hull of `X`. -/
noncomputable def volume : ℝ := (M.hull X).volume

/-- If the trace of `Y` is at most `m` times that of `X`, then the volume of the b-divisor `Y` is
at most `m ^ n` times the volume of the trace of `X`. -/
theorem volume_le_pow_mul {m : ℕ} (le : M.trace Y ≤ m • M.trace X) :
    Y.volume ≤ m ^ n * M.volume X := by
  rw [volume, ← volume_nsmul]
  refine volume_le_of_ell_le fun s ↦ Submodule.finrank_mono ?_
  rw [smul_smul]
  exact M.sections_le_hull (by grw [map_nsmul, le, smul_smul])

/-- A Weil divisor has positive volume if a multiple of it lies above the trace of a big
b-divisor. -/
theorem volume_pos (big : Y.IsBig) {m : ℕ} (le : M.trace Y ≤ m • M.trace X) : 0 < M.volume X :=
  pos_of_mul_pos_right (big.trans_le (M.volume_le_pow_mul le)) (by positivity)

/-- If the traces of `Y + q X` have positive volume for all `q : ℕ`, then the trace of `X` is
pseudo-effective: the trace of `m X + A` has positive volume for each `m : ℕ` and each big `A`. -/
theorem volume_nsmul_add_pos (pos : ∀ q : ℕ, 0 < M.volume (Y + q • X)) (big : A.IsBig) (m : ℕ) :
    0 < M.volume (m • X + A) := by
  -- For large `R` add `Y + R m X` to the big `R A - Y`.
  obtain ⟨R, -, room : (R • A - Y).IsBig⟩ := big.exists_nsmul_sub Y
  have sum_big : (M.hull (Y + (R * m) • X) + (R • A - Y)).IsBig := .add (pos _) room
  refine M.volume_pos sum_big (m := R) (le_of_eq ?_)
  simp only [map_add, map_sub, map_nsmul, trace_hull]
  module

end ProjectiveModel

end FunctionField


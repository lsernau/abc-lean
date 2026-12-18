import Lib.Elimination.Tactic
import Lib.Field.Adjoin
import Lib.Height.Ratio
import Lib.NumberField.Place.Degree
import Lib.Padic.Place.Split
import Lib.Padic.Ramification.Ax
import Lib.Valuation.Inertia.FrobeniusLift

/-!
# Exceptional sets of places

This file measures sets of `p`-adic places of `ℂ` (isomorphisms `ℂ ≃ ℂ_p`, for all primes `p`) by
their *mass*. All places above `p` together have the mass `log p`, and those above a prime `𝔭` of a
number field `k` have the share `e f / [k : ℚ]` of it. A property holds outside a set of mass at
most `B` (`OutsideFewPlaces`) if it holds wherever `F < log p`, for some function `F ≥ 0` of
Arakelov degree at most `B`. Masses add, and by Markov's inequality (`lt_mul_log`) the zeros of high
order of an algebraic number have a small share of its height (`pow_lt_abs_pow`). So the places
above the divisors of `N` have mass at most `log N` (`not_dvd`). Conversely, a small mass covers all
places above only few primes of a number field (`exists_finset`). The last section adds masses of
the form `H / σ s`, for the terms `σ s` of a `GrowthScale`.

The mass of the places at which `k` is ramified, that is, not in the inertia field, measures the
discriminant: it is at most `log |disc k|` (`le_inertiaField`), and it bounds the logarithmic root
discriminant up to wild ramification (`log_rootDiscr_le`). The first section bounds ramification
indices by degrees over the inertia field and by indices of subgroups. The file is used for the
primes of bad reduction of abelian varieties, the ramified primes of Galois representations, the
Lang–Silverman inequality and Galois orbits on Shimura varieties.

Reference: Serre, Quelques applications du théorème de densité de Chebotarev, 1981, §1.
-/

open AbsoluteValue IsDedekindDomain Module NumberField PadicPlace Real

/-! ### Ramification at a place -/

namespace PadicPlace

variable {p e n : ℕ} [Fact p.Prime] (v : PadicPlace p) {K : IntermediateField ℚ ℂ}

/-- The field `k` has ramification index at most `e` at the place: `p` divides the `e`-th power of
each member of the maximal ideal. An example is `ℚ(√p)` with `e = 2`. -/
def RamificationLE (k : Set ℂ) (e : ℕ) : Prop := ∀ a ∈ k, v.abs a < 1 → v.abs a ^ e ≤ v.abs p

variable {v}

/-- The prime `p` is a uniformiser of the inertia field and its subfields. -/
theorem ramificationLE_one (le : K ≤ v.inertiaField) : v.RamificationLE K 1 :=
  fun _ ha lt ↦ (pow_one _).trans_le (abs_le_of_mem_inertiaField (le ha) lt)

theorem RamificationLE.mono {k : Set ℂ} (h : v.RamificationLE k e) (le : e ≤ n) :
    v.RamificationLE k n :=
  fun a ha lt ↦ (pow_le_pow_of_le_one (v.abs.nonneg a) lt.le le).trans (h a ha lt)

/-- A finite extension multiplies the ramification index by at most its degree. -/
theorem RamificationLE.of_finrank_mul_le (h : v.RamificationLE K e) {E : IntermediateField K ℂ}
    [FiniteDimensional K E] (le : finrank K E * e ≤ n) : v.RamificationLE E n := by
  -- A power `a ^ m`, with `m` at most the degree of `a`, has the size of a member `r` of `K`.
  intro a ha lt
  obtain ⟨m, r, pos, m_le, same⟩ := v.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (IsAlgebraic.of_finite K (⟨a, ha⟩ : E)).algebraMap
  replace same : v.abs a ^ m = v.abs r := congrArg NNReal.toReal same
  replace m_le : m ≤ finrank K E := m_le.trans (E.natDegree_minpoly_le_finrank ha)
  calc v.abs a ^ n ≤ v.abs a ^ (m * e) :=
        pow_le_pow_of_le_one (v.abs.nonneg a) lt.le (by grw [m_le, le])
    _ = v.abs r ^ e := by rw [pow_mul, same]
    _ ≤ v.abs p := h r r.2 (same.ge.trans_lt (pow_lt_one₀ (v.abs.nonneg a) lt pos.ne'))

/-- If `ϖ ∈ k` has `|ϖ| < 1` and `ϖ ^ n` divides `z`, then `p ^ n` divides `z ^ e`. -/
theorem RamificationLE.pow_le_pow {k : Set ℂ} (h : v.RamificationLE k e) {ϖ z : ℂ} (mem : ϖ ∈ k)
    (lt : v.ring.valuation ϖ < 1) (le : v.ring.valuation z ≤ v.ring.valuation ϖ ^ n) :
    v.abs z ^ e ≤ v.abs p ^ n := by
  rw [← map_pow, ring_valuation_le_iff] at le
  grw [le, map_pow, pow_right_comm, h ϖ mem (ring_valuation_lt_one_iff.1 lt)]

/-- Let `H` be a group of automorphisms of `ℂ` of finite index at most `n`. The fixed field of the
inertia elements of `H` has ramification index at most `n`. -/
theorem ramificationLE_of_index_mem {H : Subgroup (ℂ ≃+* ℂ)} (index : H.index ∈ Set.Icc 1 n) :
    v.RamificationLE (FixedPoints.intermediateField (F := ℚ) (E := ℂ) ↥(H ⊓ v.inertia)) n := by
  -- The inertia elements `I` of `H` have index at most `n` in the inertia group.
  let I := H.comap v.inertia.subtype
  obtain ⟨pos, le⟩ : I.index ∈ Set.Icc 1 n := H.index_comap_mem_Icc _ index
  have : I.FiniteIndex := ⟨by omega⟩
  exact .mono (fun z fixed ↦ abs_pow_index_le fun τ : I ↦ fixed ⟨_, τ.2, τ.1.2⟩) le

/-- On a field of ramification index at most `e`, the absolute values below one are at most
`p ^ (-1 / e)`. -/
theorem RamificationLE.abs_le_exp {k : Set ℂ} (h : v.RamificationLE k e) {z : ℂ} (mem : z ∈ k)
    (lt : v.abs z < 1) : v.abs z ≤ exp (-(log p / e)) := by
  obtain rfl | ne := eq_or_ne e 0
  · simpa using lt.le
  refine le_of_pow_le_pow_left₀ ne (exp_nonneg _) ((h z mem lt).trans_eq ?_)
  simp [← exp_nat_mul, mul_div_cancel₀, ne, exp_neg, exp_log, NeZero.pos, v.isPadic_abs.apply_prime]

end PadicPlace

/-! ### Masses -/

/-- The property `P` holds at all `p`-adic places of `ℂ` outside an exceptional set of *mass*, or
logarithmic size, at most `B`: it holds wherever `F < log p`, for some function `F ≥ 0` of the
places of Arakelov degree at most `B` (`arithmeticPlaces.DegreeLE`). This is an effective form of
"for all but finitely many primes": it refines the bound `∑ log p ≤ B` for a set of bad primes, as
`P` may fail at only some places above `p`. In terms of a number field `k` of degree `d`: if `P`
fails at all places above the primes `𝔭 ∈ T`, with ramification indices `e`, then
`∑_{𝔭 ∈ T} e log N𝔭 / d ≤ B` (`primeAverage_le`). -/
def OutsideFewPlaces (B : ℝ) (P : WithPrime → Prop) : Prop :=
  ∃ F ≥ 0, arithmeticPlaces.DegreeLE F B ∧ ∀ w, F w.v.abs < log w.l → P w

namespace OutsideFewPlaces

variable {B B' : ℝ} {P Q : WithPrime → Prop}

/-- A property that holds at all places holds outside mass zero. -/
theorem of_forall (h : ∀ w, P w) : OutsideFewPlaces 0 P :=
  ⟨0, le_rfl, by simpa using! degreeLE_mul_arch 0, fun w _ ↦ h w⟩

theorem mono (h : OutsideFewPlaces B P) (imp : ∀ w, P w → Q w) : OutsideFewPlaces B Q :=
  h.imp fun _ ⟨nonneg, degree, holds⟩ ↦ ⟨nonneg, degree, fun w lt ↦ imp w (holds w lt)⟩

theorem trans_le (h : OutsideFewPlaces B P) (le : B ≤ B') : OutsideFewPlaces B' P :=
  h.imp fun _ ⟨nonneg, degree, holds⟩ ↦ ⟨nonneg, degree.trans_le le, holds⟩

theorem nonneg (h : OutsideFewPlaces B P) : 0 ≤ B :=
  h.elim fun _ ⟨nonneg, degree, _⟩ ↦ degree.nonneg fun w _ ↦ nonneg w

/-- Finitely many properties hold together outside a set whose mass is at most the sum of the
bounds.
-/
theorem «forall» {ι : Type*} [Fintype ι] {B : ι → ℝ} {P : ι → WithPrime → Prop}
    (h : ∀ i, OutsideFewPlaces (B i) (P i)) : OutsideFewPlaces (∑ i, B i) (∀ i, P i ·) := by
  -- Add the functions.
  choose F nonneg degree holds using h
  refine ⟨_, fun w ↦ Finset.sum_nonneg fun i _ ↦ nonneg i w, .sum degree _, fun w lt i ↦ ?_⟩
  exact holds i w ((Finset.single_le_sum (fun i _ ↦ nonneg i _) (Finset.mem_univ i)).trans_lt lt)

theorem and (hP : OutsideFewPlaces B P) (hQ : OutsideFewPlaces B' Q) :
    OutsideFewPlaces (B + B') fun w ↦ P w ∧ Q w := by
  simpa [Fin.forall_fin_two] using OutsideFewPlaces.forall (B := ![B, B']) (P := ![P, Q])
    (Fin.forall_fin_two.2 ⟨hP, hQ⟩)

/-- **Markov's inequality.** For an integer `c > 0`, a function `F ≥ 0` of Arakelov degree at most
`a` is below `c log p` outside a set of mass at most `a / c`. -/
theorem lt_mul_log {F : AbsoluteValue ℂ ℝ → ℝ} {a : ℝ} {c : ℕ} (nonneg : ∀ w, 0 ≤ F w)
    (degree : arithmeticPlaces.DegreeLE F a) (pos : 0 < c) :
    OutsideFewPlaces (a / c) fun w ↦ F w.v.abs < c * log w.l :=
  ⟨((c : ℝ)⁻¹ * F ·), fun w ↦ by positivity [nonneg w],
    (degree.const_mul _).trans_le (inv_mul_eq_div ..).le,
    fun _ ↦ (inv_mul_lt_iff₀ (Nat.cast_pos.2 pos)).1⟩

/-- **Zeros of high order have small mass.** The places at which `p ^ A` divides the `n`-th power of
an algebraic number `x ≠ 0` have mass at most `n h(x) / A`, by the product formula. -/
theorem pow_lt_abs_pow {x : ℂ} (hx : IsAlgebraic ℚ x) (ne : x ≠ 0) {A : ℕ} (hA : 0 < A) (n : ℕ) :
    OutsideFewPlaces (n * absLogHeight₁ x / A) fun w ↦ w.v.abs w.l ^ A < w.v.abs x ^ n := by
  -- Apply Markov's inequality to `n` times the local height of `1 / x`, and compare logarithms.
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ n * log⁺ (w x⁻¹)) (n * absLogHeight₁ x) := by
    simpa using (hasDegree_posLog hx.inv).upper.const_mul n
  refine (lt_mul_log (fun w ↦ mul_nonneg n.cast_nonneg posLog_nonneg) degree hA).mono
    fun w lt ↦ (log_lt_log_iff (by simp [NeZero.ne]) (by simp [ne])).1 ?_
  have pole_lt : n * log (w.v.abs x⁻¹) < A * log w.l :=
    lt_of_le_of_lt (by grw [posLog_apply, ← le_max_right]) lt
  simpa [w.v.isPadic_abs.apply_prime] using neg_lt_neg pole_lt

/-- The places above the divisors of a positive integer `N` have mass at most `log N`. -/
theorem not_dvd {N : ℕ} (pos : 0 < N) : OutsideFewPlaces (log N) (¬·.l ∣ N) := by
  -- Where `|p| < |N|`, the prime `p` does not divide `N`.
  have few : OutsideFewPlaces (log N) fun w ↦ w.v.abs w.l < w.v.abs N := by
    simpa [absLogHeight₁_natCast] using
      pow_lt_abs_pow (isAlgebraic_natCast N) (mod_cast pos.ne') one_pos 1
  exact few.mono fun w lt dvd ↦
    lt.not_ge (w.v.isPadic_abs.isNonarchimedean.abs_natCast_le_of_dvd dvd)

/-- If `N > 0` and `N x` is an algebraic integer, then `|x| ≤ 1` at the places that do not lie above
a divisor of `N`, so outside a set of mass at most `log N`. -/
theorem abs_le_one {N : ℕ} (pos : 0 < N) {x : ℂ} (integral : IsIntegral ℤ (N * x)) :
    OutsideFewPlaces (log N) (·.v.abs x ≤ 1) :=
  (not_dvd pos).mono fun w coprime ↦
    calc w.v.abs x = w.v.abs (N * x) := by
          rw [map_mul, w.v.isPadic_abs.apply_natCast_eq_one_iff.2 coprime, one_mul]
      _ ≤ 1 := w.v.abs_le_one_of_isIntegral integral

/-- The primes up to `n` have mass at most `n ^ 2`: they divide `n!`. -/
theorem natCast_lt (n : ℕ) : OutsideFewPlaces (n * n) (n < ·.l) := by
  refine ((not_dvd n.factorial_pos).trans_le ?_).mono fun w ↦ ?_
  · grw [Nat.factorial_le_pow, Nat.cast_pow, log_pow, log_le_self n.cast_nonneg]
  · simp [w.prime.out.dvd_factorial]

/-- A number field `k` is unramified outside a set of mass at most `log |disc k|`. The proof takes
the places above the divisors of the discriminant. -/
theorem le_inertiaField (k : IntermediateField ℚ ℂ) [NumberField k] :
    OutsideFewPlaces (log (discr k).natAbs) (k ≤ ·.v.inertiaField) :=
  (not_dvd (by positivity [discr_ne_zero k])).mono fun w ↦ w.v.le_inertiaField_of_not_dvd_discr

open Height in
/-- Let the complex vector `v` have `m` coordinates, whose ratios lie in a number field `k`, and let
`h(v)` be its absolute logarithmic height. The ratios have absolute value at most `1` outside mass
`m² [k : ℚ] h(v)`. -/
theorem _root_.HasRatiosIn.outsideFewPlaces_apply_le_one {κ : Type} [Fintype κ] {v : κ → ℂ}
    {k : IntermediateField ℚ ℂ} [NumberField k] (h : HasRatiosIn k v) :
    OutsideFewPlaces (Fintype.card κ ^ 2 * (finrank ℚ k * absLogHeight v)) fun w ↦
      ∀ c : κ × κ, w.v.abs (v c.1 / v c.2) ≤ 1 := by
  -- Each ratio has a denominator `n` that is at most its height relative to `k`.
  suffices ∀ c : κ × κ, OutsideFewPlaces (finrank ℚ k * absLogHeight v) fun w ↦
      w.v.abs (v c.1 / v c.2) ≤ 1 from (OutsideFewPlaces.forall this).trans_le (by simp [sq])
  intro (i, j)
  let x : k := ⟨v i / v j, h i j⟩
  obtain ⟨n, ne, le : n ≤ mulHeight₁ x, integral : IsIntegral ℤ (n * x)⟩ :=
    exists_nat_le_mulHeight₁ x
  have mass : log n ≤ finrank ℚ k * absLogHeight v := by
    grw [le, ← logHeight₁_eq_log_mulHeight₁, ← finrank_mul_absLogHeight₁, ← absLogHeight₁_coe,
      h.absLogHeight₁_div_le]
  exact (abs_le_one ne.bot_lt (integral.algebraMap (B := ℂ))).trans_le mass

/-! ### Masses and primes of a number field -/

section

variable {k : Type*} [Field k] [NumberField k] [Algebra k ℂ]

/-- **The mass bounds the degree of a divisor.** Let the property `P` of the `p`-adic places hold
outside a set of mass at most `B` (`OutsideFewPlaces`). Let the divisor `∑ b 𝔭 · 𝔭` of `k` have
coefficients at most the ramification indices, and let `P` fail at all places above the primes with
`b 𝔭 > 0`. Then `∑ b 𝔭 log N𝔭 / [k : ℚ] ≤ B`. -/
theorem primeAverage_le (h : OutsideFewPlaces B P) {b : HeightOneSpectrum (𝓞 k) → ℝ}
    (finite : b.HasFiniteSupport) (b_le : ∀ 𝔭, b 𝔭 ≤ 𝔭.asIdeal.ramificationIdx (𝓞 ℚ))
    (fails : ∀ 𝔭, 0 < b 𝔭 → ∀ v, v.abs.LiesOver (Place.finite 𝔭).abs → ¬P ⟨𝔭.p, v⟩) :
    primeAverage b ≤ B := by
  -- It suffices that the function `F` of the mass bounds the local degree of the divisor on all
  -- conjugates of a place `v` above each prime `𝔭` with `b 𝔭 > 0`.
  obtain ⟨F, nonneg, degree, holds⟩ := h
  rw [← placeAverage_divisorSize]
  refine degree.placeAverage_le Gal(ℂ/k) nonneg ?_
  rintro (_ | 𝔭) pos
  · exact pos.false.elim
  obtain ⟨v, below⟩ := PadicPlace.exists_liesOver 𝔭
  refine ⟨v.abs, .finite v.isPadic_abs, below, fun g ↦ ?_⟩
  -- At the conjugate `u` the property fails, so `F` is at least `log p`.
  let u : WithPrime := ⟨_, g.toRingEquiv.trans v⟩
  have step_nonneg := (Place.finite 𝔭).valueGroupStep_nonneg
  have exceptional : ¬P u := fails 𝔭 (pos_of_mul_pos_left pos step_nonneg) u.v (below.comp g)
  calc b 𝔭 * (Place.finite 𝔭).valueGroupStep ≤ log u.l := by
        grw [b_le, ← Place.valueGroupStep_under, Place.valueGroupStep_under_rat]
    _ ≤ F u.v.abs := le_of_not_gt fun lt ↦ exceptional (holds u lt)

open Finset in
/-- **Few primes are exceptional.** Let `P` hold outside mass `B`, and let `k` have degree `d`.
There is a set `T` of at most `2 d B` primes of `k`, with `∑_{𝔭 ∈ T} log N𝔭 ≤ d B`, such that `P`
holds at some place above each other prime. -/
theorem exists_finset (h : OutsideFewPlaces B P) (k : Type*) [Field k] [NumberField k]
    [Algebra k ℂ] : ∃ T : Finset (HeightOneSpectrum (𝓞 k)),
      ∑ 𝔭 ∈ T, 𝔭.logNorm ≤ finrank ℚ k * B ∧ #T ≤ 2 * (finrank ℚ k * B) ∧
      ∀ 𝔭 ∉ T, ∃ v, v.abs.LiesOver (Place.finite 𝔭).abs ∧ P ⟨𝔭.p, v⟩ := by
  -- Both bounds hold for each finite part `T` of the set `S` of primes above which `P` always
  -- fails.
  let S := {𝔭 : HeightOneSpectrum (𝓞 k) |
    ∀ v, v.abs.LiesOver (Place.finite 𝔭).abs → ¬P ⟨𝔭.p, v⟩}
  have sum_le (T : Finset (HeightOneSpectrum (𝓞 k))) (subset : ↑T ⊆ S) :
      ∑ 𝔭 ∈ T, 𝔭.logNorm ≤ finrank ℚ k * B := by
    rw [← div_le_iff₀' (mod_cast finrank_pos), ← truncatedCount_coe, truncatedCount_eq_primeAverage]
    exact h.primeAverage_le (T.finite_toSet.subset Set.support_indicator_subset)
      (fun 𝔭 ↦ (Set.indicator_le_self' (by simp) 𝔭).trans (mod_cast Ideal.ramificationIdx_pos ..))
      fun 𝔭 pos ↦ subset (Set.mem_of_indicator_ne_zero pos.ne')
  have card_le (T : Finset (HeightOneSpectrum (𝓞 k))) (subset : ↑T ⊆ S) :
      #T ≤ 2 * (finrank ℚ k * B) := by
    have log_ge (𝔭 : HeightOneSpectrum (𝓞 k)) : 1 ≤ 2 * 𝔭.logNorm := by
      grw [HeightOneSpectrum.logNorm, ← (HeightOneSpectrum.one_lt_absNorm 𝔭).nat_succ_le]
      exact_mod_cast (by linarith [log_two_gt_d9] : 1 ≤ 2 * log 2)
    grw [← sum_le T subset, mul_sum, ← log_ge]
    simp
  -- So `S` is finite.
  have finite : S.Finite := by
    by_contra! infinite
    obtain ⟨n, large⟩ := exists_nat_gt (2 * (finrank ℚ k * B))
    obtain ⟨T, subset, rfl⟩ := infinite.exists_subset_card_eq n
    exact large.not_ge (card_le T subset)
  exact ⟨finite.toFinset, sum_le _ (by simp), card_le _ (by simp), by simp [S]⟩

end

variable {k : IntermediateField ℚ ℂ} [NumberField k]

/-- **The mass bounds conductor and discriminant.** Let the places at which `k` is ramified and
those above a finite set `S` of primes have mass at most `B` together. Then the truncated count
`(∑_{𝔭 ∈ S} log N𝔭) / [k : ℚ]` plus the logarithmic root discriminant `log |disc k| / [k : ℚ]` is at
most `B + 6 [k : ℚ]`. The last term bounds the wild ramification. -/
theorem truncatedCount_add_log_rootDiscr_le {S : Set (HeightOneSpectrum (𝓞 k))} (finite : S.Finite)
    (h : OutsideFewPlaces B fun w ↦
      k ≤ w.v.inertiaField ∧ ∀ 𝔭 ∈ S, ¬w.v.abs.LiesOver (Place.finite 𝔭).abs) :
    truncatedCount S + log (rootDiscr k) ≤ B + 6 * finrank ℚ k := by
  -- The divisor `∑_S 𝔭 + ∑ (e - 1) 𝔭` has degree at most `B`. Add Hensel's bound.
  let e (𝔭 : HeightOneSpectrum (𝓞 k)) := 𝔭.asIdeal.ramificationIdx (𝓞 ℚ)
  let a := S.indicator fun _ ↦ (1 : ℝ)
  have : a.HasFiniteSupport := finite.subset Set.support_indicator_subset
  have le (𝔭) : a 𝔭 + (e 𝔭 - 1) ≤ e 𝔭 := by
    linarith [S.indicator_le_self' (f := fun _ ↦ (1 : ℝ)) (by simp) 𝔭]
  have degree_le : primeAverage (fun 𝔭 ↦ a 𝔭 + (e 𝔭 - 1)) ≤ B := by
    -- Below a place that is not exceptional, a prime is unramified and not in `S`.
    refine h.primeAverage_le (by fun_prop) le fun 𝔭 pos v below ⟨fixes, off⟩ ↦ ?_
    have unramified : e 𝔭 = 1 := v.ramificationIdx_eq_one_of_inertia_fixed below fun x ↦
      v.mem_ring_inertiaField (fixes x.2)
    have notMem : 𝔭 ∉ S := (off 𝔭 · below)
    simp [a, unramified, notMem] at pos
  grw [log_rootDiscr_le_add_primeAverage ℚ k, log_rootDiscr_rat, zero_add, ← add_assoc,
    truncatedCount_eq_primeAverage, ← primeAverage_add this, degree_le]

/-- If the places at which `k` is ramified have mass at most `B`, then
`log |disc k| / [k : ℚ] ≤ B + 6 [k : ℚ]`. -/
theorem log_rootDiscr_le (h : OutsideFewPlaces B (k ≤ ·.v.inertiaField)) :
    log (rootDiscr k) ≤ B + 6 * finrank ℚ k := by
  simpa [truncatedCount] using truncatedCount_add_log_rootDiscr_le Set.finite_empty (by simpa)

/-- Let the places at which `k` is ramified have mass at most `B`, let `d = [k : ℚ] ≤ σ s`, and let
`E = (1 + log d) ^ b + log |disc k| / d` be the error term of height inequalities over `k`
(`degreeDiscrError`). Then `b E + 1 ≤ σ (s + 10) (B + 1)`. The exponent `b` is at most `σ.dim s`, so
that `σ s ^ b ≤ σ (s + 1)`; the offset `10` is a crude allowance for the other operations. -/
theorem mul_degreeDiscrError_le (h : OutsideFewPlaces B (k ≤ ·.v.inertiaField)) {σ : GrowthScale}
    {b s : ℕ} (hb : b ≤ σ.dim s) (degree_le : finrank ℚ k ≤ σ s) :
    b * degreeDiscrError k b + 1 ≤ σ (s + 10) * (B + 1) := by
  -- The error is at most `d ^ b + B + 6 d` for `d = [k : ℚ]`. The terms without `B` arise from `b`
  -- and `d` by a few operations, each of which costs one level; ten levels are more than enough.
  have rest_le : (b * (finrank ℚ k ^ b + 6 * finrank ℚ k) + 1 : ℝ) ≤ σ (s + 10) := by small
  calc _ ≤ b * B + (b * (finrank ℚ k ^ b + 6 * finrank ℚ k) + 1) := by
        grw [degreeDiscrError_le, h.log_rootDiscr_le]
        linarith
    _ ≤ σ (s + 10) * B + σ (s + 10) := by
        grw [rest_le, show b ≤ σ (s + 10) by small]
        exact h.nonneg
    _ = _ := (mul_add_one ..).symm

/-- If all places above `p` are exceptional, the mass is at least `log p`. -/
theorem log_le (h : OutsideFewPlaces B P) {p : ℕ} [Fact p.Prime] (fails : ∀ v, ¬P ⟨p, v⟩) :
    log p ≤ B := by
  -- The function of the mass is at least `log p` at all conjugates of a place `v` above `p`.
  obtain ⟨F, nonneg, degree, holds⟩ := h
  obtain ⟨v⟩ : Nonempty (PadicPlace p) := inferInstance
  have large (u : PadicPlace p) : log p ≤ F u.abs := le_of_not_gt fun lt ↦ fails u (holds ⟨p, u⟩ lt)
  simpa using degree.liouville_inequality ℚ Gal(ℂ/ℚ) nonneg (.finite v.isPadic_abs)
    fun g ↦ large (g.toRingEquiv.trans v)

/-! ### Adding masses in a growth scale -/

variable {σ : GrowthScale} {μ H : ℝ} {q s s' t : ℕ}

/-- A factor `σ q` in a mass bound can be removed by lowering the denominator: a set of mass at
most `σ q * (H / σ s')` has mass at most `H / σ s` if `s'` exceeds `q` and `s`. -/
theorem absorb (few : OutsideFewPlaces μ P) (le : μ ≤ σ q * (H / σ s')) (levels : max q s < s') :
    OutsideFewPlaces (H / σ s) P := by
  have pos := σ.cast_pos s
  have nonneg : 0 ≤ H := by simpa [le_div_iff₀, σ.cast_pos] using few.nonneg.trans le
  refine few.trans_le (le.trans ?_)
  grw [σ.mul_div_le nonneg (by small) levels, ← σ.mono (le_max_right q s)]

/-- At most `σ q` properties, each true outside mass `H / σ s'`, hold together outside mass
`H / σ s` if `H ≥ 0` and `s'` exceeds `q` and `s`. -/
theorem forall_of_card_le {ι : Type*} [Fintype ι] {P : ι → WithPrime → Prop}
    (few : ∀ i, OutsideFewPlaces (H / σ s') (P i)) (nonneg : 0 ≤ H)
    (card_le : Fintype.card ι ≤ σ q) (levels : max q s < s') :
    OutsideFewPlaces (H / σ s) (∀ i, P i ·) :=
  (OutsideFewPlaces.forall few).absorb
    (by grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]) levels

/-- Two properties that are true outside mass `H / σ s'` hold together outside mass `H / σ s` if
`s < s'`. -/
theorem and_of_lt (hP : OutsideFewPlaces (H / σ s') P) (hQ : OutsideFewPlaces (H / σ s') Q)
    (levels : s < s') : OutsideFewPlaces (H / σ s) fun w ↦ P w ∧ Q w :=
  have nonneg := hP.nonneg
  (hP.and hQ).absorb (by grw [← σ.two_le s, Nat.cast_two, two_mul]) (by omega)

/-- A set of mass at most `σ q` has mass at most `H / σ s` if `σ t ≤ H` and `t` exceeds `q` and
`s`. -/
theorem of_le_size (few : OutsideFewPlaces μ P) (le : μ ≤ σ q) (top : σ t ≤ H)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) P :=
  few.absorb (by grw [le, ← (one_le_div (σ.cast_pos t)).2 top, mul_one]) levels

/-- The divisors of an integer `0 < N ≤ 2 ^ σ q` have mass at most `H / σ s` if `σ t ≤ H` and `t`
exceeds `q` and `s`. -/
theorem not_dvd_of_le {N : ℕ} (top : σ t ≤ H) (pos : 0 < N) (le : N ≤ 2 ^ σ q)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) (¬·.l ∣ N) :=
  (not_dvd pos).of_le_size (σ.log_natCast_le le) top levels

/-- An integer `0 < N ≤ 2 ^ σ q` is a unit outside mass `H / σ s` if `σ t ≤ H` and `t` exceeds `q`
and `s`. -/
theorem valuation_natCast_eq_one {N : ℕ} (top : σ t ≤ H) (pos : 0 < N) (le : N ≤ 2 ^ σ q)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) (·.v.ring.valuation N = 1) :=
  (not_dvd_of_le top pos le levels).mono fun w not_dvd ↦
    AbsoluteValue.valuation_eq_one_iff.2 (w.v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)

end OutsideFewPlaces

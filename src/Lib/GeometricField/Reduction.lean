import Lib.Cartier.Reduction
import Lib.GeometricField.PlaceSum
import Lib.Valuation.ZariskiRiemann.Ultraproduct

/-!
# Reduction of `ℂ(t)^alg` modulo almost all primes

This file transfers inequalities between degrees of divisors from characteristic `p` to
`Ω = ℂ(t)^alg`. A *place* is a nontrivial absolute value trivial on the constants, and a *level* is
a finite extension of `ℂ(t)`. Degrees of functions of the place (`PlaceSystem.DegreeLE`) are
normalised so that `t` has height one. We fix a reduction `red`: maps `Ω → k(t)^alg`, one for
each prime `p`, with `k` of characteristic `p`, that respect each given sum and product for
*almost all* `p`, that is, along a fixed ultrafilter.

For almost all `p`, each place modulo `p` *agrees* on a given finite set with a place of `Ω`: it
gives the reductions the same absolute values (`eventually_exists_agree`). That place comes from an
ultraproduct of valuation rings. So a bound for a degree passes from `Ω` to almost all reductions
(`eventually_degreeLE`), and degrees converge (`tendsto_degree`). Conversely, if functions of
large degree modulo `p` lie in the limit below a function `γ ≥ 0` of the places of `Ω`, then `γ` has
large degree (`degreeGE_of_eventually`). This is used in
`New.Curves.CanonicalClass.FunctionField`.

Reference: Deuring, Reduktion algebraischer Funktionenkörper nach Primdivisoren des
Konstantenkörpers, Math. Z. 47, 1942; for ultraproducts of globally valued fields, Ben Yaacov,
Hrushovski, arXiv 2212.07269, 2022.
-/

open Cartier Filter Real Set Topology

namespace GeometricField

/-- A fixed reduction of `ℂ` modulo almost all primes. -/
noncomputable def constants : ReductionOfConstants ℂ := (nonempty_reductionOfConstants ℂ).some

/-- The algebraically closed field of characteristic `p` to which `ℂ` is reduced modulo `p`. -/
abbrev ConstantsMod (p : Nat.Primes) : Type := constants.κ p

/-- The reduction of the constants extends to `Ω = ℂ(t)^alg`, with `t` reduced to `t`. -/
theorem exists_red : ∃ red : ∀ p, Ω → Ω (ConstantsMod p),
    IsAlmostAlgHom constants.constHom red ∧ ∀ᶠ p in primeUltrafilter, red p gen = gen _ := by
  obtain ⟨red, hom, gen_eq⟩ := exists_isAlmostAlgHom_apply_eq constants.constHom
    isTranscendenceBasis_gen (Ω := fun p ↦ Ω (ConstantsMod p)) (x := fun _ _ ↦ gen _)
    fun _ ↦ isTranscendenceBasis_gen.1
  exact ⟨red, hom, gen_eq ()⟩

/-- A fixed reduction of `Ω = ℂ(t)^alg` modulo almost all primes: maps to the fields `k(t)^alg`, for
`k = ConstantsMod p`, that extend the reduction of the constants, take `t` to `t` (`red_gen`), and
respect each given sum and product for almost all `p` (`red_hom`). It takes the place of spreading
out a curve and passing to its fibres. -/
noncomputable def red : ∀ p, Ω → Ω (ConstantsMod p) := exists_red.choose

/-- For almost all `p` reduction respects any given sum or product, and on the constants it
represents their embedding in the ultraproduct. -/
theorem red_hom : IsAlmostAlgHom constants.constHom red := exists_red.choose_spec.1

/-- For almost all `p` the reduction of `t` is `t`. -/
theorem red_gen : ∀ᶠ p in primeUltrafilter, red p gen = gen _ := exists_red.choose_spec.2

variable {S : Set Ω}

/-- On a finite set `S`, each power `c ≥ 0` of a place is given by a place. For `c = 0` take one
where `S` has neither zeros nor poles. -/
theorem Place.exists_log_abs_eq_mul (v : Place) (hS : S.Finite) {c : ℝ} (hc : 0 ≤ c) :
    ∃ v' : Place, ∀ a ∈ S, log (v'.abs a) = c * log (v.abs a) := by
  obtain rfl | pos := hc.eq_or_lt
  · obtain ⟨N, Z, -, units⟩ := exists_level_forall_log_abs_eq_zero hS
    obtain ⟨v', off⟩ := (Place.under_surjective N).exists.1 Z.exists_notMem
    exact ⟨v', by simpa using units v' off⟩
  · exact ⟨v.rpow pos, fun a _ ↦ v.log_abs_rpow pos a⟩

variable (S) in
/-- A place `v` of `Ω` and a place `w` modulo `p` *agree* on `S` if `|a|` at `v` equals the
absolute value of the reduction of `a` at `w`, for each `a ∈ S`. The picture is a
curve with good reduction, on which the zeros and poles of the members of `S` have distinct
reductions, with `w`, suitably scaled, above the reduction of the point below `v`. -/
def Place.Agree {p} (v : Place) (w : Place (ConstantsMod p)) : Prop :=
  ∀ a ∈ S, w.abs (red p a) = v.abs a

/-- If a member of `S` vanishes exactly when its reduction does, then places at which the logarithms
of the absolute values are equal agree on `S`. -/
theorem Place.Agree.of_log_eq {p} {v : Place} {w : Place (ConstantsMod p)}
    (zero_iff : ∀ a ∈ S, a = 0 ↔ red p a = 0)
    (eq : ∀ a ∈ S, log (w.abs (red p a)) = log (v.abs a)) : v.Agree S w := fun a ha ↦ by
  obtain rfl | ne := eq_or_ne a 0
  · simp [(zero_iff 0 ha).1 rfl]
  · exact log_injOn_pos (w.abs.pos ((zero_iff a ha).not.1 ne)) (v.abs.pos ne) (eq a ha)

/-- Let `v` and `w` agree on `S`. If `u` is the `c`-th power of `v` on `S`, it agrees with the
`c`-th power of `w`. -/
theorem Place.Agree.rpow {p} {u v : Place} {w : Place (ConstantsMod p)} (agree : v.Agree S w)
    {c : ℝ} (pos : 0 < c) (power : ∀ a ∈ S, log (u.abs a) = c * log (v.abs a)) :
    u.Agree S (w.rpow pos) :=
  .of_log_eq (fun a ha ↦ by rw [← w.abs.eq_zero, agree a ha, v.abs.eq_zero])
    fun a ha ↦ by rw [w.log_abs_rpow, agree a ha, power a ha]

/-- Given a place `w p` modulo each prime `p`, there is a place `v` of `Ω`, their *limit*, such that
each function that is integral at `v` has an integral reduction at almost all `w p`. -/
theorem exists_forall_eventually_mem_ring (w : ∀ p, Place (ConstantsMod p)) :
    ∃ v : Place, ∀ {a}, a ∈ v.ring → ∀ᶠ p in primeUltrafilter, red p a ∈ (w p).ring := by
  -- The numbers with almost always integral reduction form a valuation ring `O` over `ℂ`, the
  -- preimage of the ultraproduct of the rings of the `w p`. It contains the ring of a place.
  let O := (primeUltrafilter.ultraproductSubring fun p ↦ (w p).ring).comap red_hom.toUltraproduct
  have mem_iff {a} : a ∈ O ↔ ∀ᶠ p in primeUltrafilter, red p a ∈ (w p).ring := by
    rw [ValuationSubring.mem_comap, ← red_hom.classOf_eq_toUltraproduct,
      Ultrafilter.classOf_mem_ultraproductSubring]
  have above : O.IsOver ℂ := fun c ↦ mem_iff.2 <| by
    filter_upwards [red_hom.map_algebraMap c] with p ⟨_, eq⟩
      using eq ▸ (w p).abs_algebraMap_le_one _
  obtain ⟨v, subset : v.ring ≤ O⟩ := Place.exists_ring_le above
  exact ⟨v, fun ha ↦ mem_iff.1 (subset ha)⟩

variable (hS : S.Finite)
include hS

/-- For almost all `p`, each place modulo `p` agrees on a given finite set `S` with a place of `Ω`:
the members of `S` and their reductions have the same absolute values (`Place.Agree`). -/
theorem eventually_exists_agree :
    ∀ᶠ p in primeUltrafilter, ∀ w : Place (ConstantsMod p), ∃ v, Place.Agree S v w := by
  -- It suffices to treat one family `w p`, with the limit `v`. An inequality `|a| ≤ |b|` passes
  -- from `v` to the `w p`, as `a` is an integral multiple of `b`.
  refine Ultrafilter.eventually_forall_iff_forall_pi_eventually.2 fun w ↦ ?_
  obtain ⟨v, limit : ∀ {a}, a ∈ v.ring → ∀ᶠ p in primeUltrafilter, red p a ∈ (w p).ring⟩ :=
    exists_forall_eventually_mem_ring w
  have compare {a b} (le : v.abs a ≤ v.abs b) :
      ∀ᶠ p in primeUltrafilter, (w p).abs (red p a) ≤ (w p).abs (red p b) := by
    obtain ⟨c, integral, rfl⟩ := v.valuation.le_iff_exists_mul_eq.1 le
    filter_upwards [limit integral, red_hom.map_mul c b] with p le_one factor
      using (w p).valuation.le_iff_exists_mul_eq.2 ⟨_, le_one, factor.symm⟩
  -- On a level `N ⊇ S` the sizes at `v` are powers of that of a uniformiser `u`, and so are the
  -- sizes at `w p`. Hence `w p` is a power `c p ≥ 0` of `v` on `S`.
  obtain ⟨N, subset⟩ := exists_level_forall_mem hS
  have step_pos := v.valueGroupGenerator_pos N
  let u : Ω := (v.under N).uniformizer
  let c (p) := -log ((w p).abs (red p u)) / v.valueGroupGenerator N
  have power (a) (ha : a ∈ S) :
      ∀ᶠ p in primeUltrafilter, log ((w p).abs (red p a)) = c p * log (v.abs a) := by
    obtain rfl | a_ne := eq_or_ne a 0
    · exact red_hom.map_zero.mono fun p zero ↦ by simp [zero]
    lift a to N.1 using subset a ha
    let n := (v.under N).ord a
    have same : v.abs a = v.abs (u ^ n) := by simpa using v.abs_eq_zpow N a_ne
    filter_upwards [compare same.le, compare same.ge, red_hom.map_zpow u n]
      with p le ge (red_pow : red p (u ^ n) = red p u ^ n)
    -- Both sides are `n` times the logarithm of the size of `u` at `w p`.
    simp [c, n, le.antisymm ge, red_pow, v.log_abs_eq_neg_ord_mul_valueGroupGenerator, field]
  have u_le : v.abs u ≤ 1 := by simp [u, v.abs_le_one_iff N, ← WithZero.exp_zero]
  filter_upwards [limit u_le, hS.eventually_all.2 power,
    hS.eventually_all.2 fun a _ ↦ red_hom.eventually_eq_zero_iff a] with p integral power zero_iff
  obtain ⟨v', eq⟩ := v.exists_log_abs_eq_mul hS (c := c p)
    (div_nonneg (neg_nonneg.2 (log_nonpos ((w p).abs.nonneg _) integral)) step_pos.le)
  exact ⟨v', .of_log_eq zero_iff fun a ha ↦ (power a ha).trans (eq a ha).symm⟩

/-- **Degrees pass to the reductions.** Let `φ` have degree at most `a < b`, and let `S` be finite.
For almost all `p`, every function `ψ` of the places modulo `p` with `ψ w ≤ φ v` at all pairs of
places that agree on `S` has degree at most `b`. -/
theorem eventually_degreeLE {φ : Place → ℝ} {a b : ℝ} (hφ : (places ℂ).DegreeLE φ a) (lt : a < b) :
    ∀ᶠ p in primeUltrafilter, ∀ ψ, (∀ v w, Place.Agree S v w → ψ w ≤ φ v) →
      (places (ConstantsMod p)).DegreeLE ψ b := by
  -- Some `log |z| + b log⁺ |t|` lies above `φ`. Its reduction lies above `ψ`.
  obtain ⟨z, -, φ_le⟩ := hφ b lt
  filter_upwards [eventually_exists_agree ((hS.insert gen).insert z), red_gen]
    with p exists_place gen_eq ψ ψ_le
  refine ((places _).degreeLE_log_add (red p z) b).of_le fun w _ ↦ ?_
  obtain ⟨v, agree⟩ := exists_place w
  simp only [Place.Agree, forall_mem_insert, gen_eq] at agree
  calc ψ w ≤ log (v.abs z) + b * (places ℂ).infinity v :=
        (ψ_le v w agree.2.2).trans (φ_le v trivial)
    _ = _ := by simp [agree]

/-- **Degrees converge.** Let `φ` have the degree `a`, and let `S` be finite. For almost all `p` let
`b p` be the degree of a function `ψ` of the places modulo `p`, with `ψ w = φ v` at all pairs of
places that agree on `S`. Then `b p` tends to `a`. -/
theorem tendsto_degree {φ : Place → ℝ} {a : ℝ} (hφ : (places ℂ).HasDegree φ a)
    {b : Nat.Primes → ℝ} (h : ∀ᶠ p in primeUltrafilter, ∃ ψ,
      (places (ConstantsMod p)).HasDegree ψ (b p) ∧ ∀ v w, Place.Agree S v w → ψ w = φ v) :
    Tendsto b primeUltrafilter (𝓝 a) := by
  -- The bounds for the degrees of `φ` and `-φ` pass to `ψ` and `-ψ`.
  refine (nhds_basis_Icc_pos a).tendsto_right_iff.2 fun ε pos ↦ ?_
  filter_upwards [h, eventually_degreeLE hS hφ.upper (lt_add_of_pos_right _ pos),
    eventually_degreeLE hS hφ.lower (lt_add_of_pos_right _ pos)] with p ⟨ψ, hψ, eq⟩ upper lower
  constructor
  · linarith [hψ.neg.lower.le (lower _ fun v w agree ↦ neg_le_neg (eq v w agree).ge)]
  · exact hψ.lower.le (upper ψ fun v w agree ↦ (eq v w agree).le)

omit hS in
/-- The heights of the reductions of `c` converge to the height of `c`, along the ultrafilter. -/
theorem tendsto_height (c : Ω) :
    Tendsto (fun p ↦ height (red p c)) primeUltrafilter (𝓝 (height c)) :=
  tendsto_degree (finite_singleton c) (hasDegree_height c) <| .of_forall fun p ↦
    ⟨_, hasDegree_height _, fun v w agree ↦ by rw [agree c rfl]⟩

/-- **Degrees descend from the reductions.** Let `γ ≥ 0` be a function of the places of `Ω`, and let
`S ⊆ Ω` be finite. For almost all primes `p` (along `primeUltrafilter`) let the function `χ p` of
the places of the field `k(t)^alg` to which `Ω` is reduced modulo `p` (`red`) have degree at least
`q p` (`PlaceSystem.DegreeGE`), where `q p` tends to `a`. Let `γ` bound these functions in the
limit: if `γ v < b`, then for almost all `p` we have `χ p w ≤ b` at the places `w` that agree with
`v` on `S` (`Place.Agree`). Then `γ` has degree at least `a`. -/
theorem degreeGE_of_eventually {γ : Place → ℝ} (nonneg : ∀ v, 0 ≤ γ v) {q : Nat.Primes → ℝ} {a : ℝ}
    (limit : Tendsto q primeUltrafilter (𝓝 a)) {χ : ∀ p, Place (ConstantsMod p) → ℝ}
    (hχ : ∀ᶠ p in primeUltrafilter, (places (ConstantsMod p)).DegreeGE (χ p) (q p))
    (χ_le : ∀ v, ∀ b > γ v, ∀ᶠ p in primeUltrafilter, ∀ w, Place.Agree S v w → χ p w ≤ b) :
    (places ℂ).DegreeGE γ a := by
  -- Let `Z` be the zeros and poles of `S` on a level `N ⊇ S`. Take the largest divisor `D 0` on `Z`
  -- whose local height `φ 0` lies below `γ`. Raise it by `η > 0`. Modulo almost all `p` its local
  -- height `φ η` then dominates a function of degree `q p`.
  classical
  obtain ⟨N, Z, subset, units⟩ := exists_level_forall_log_abs_eq_zero hS
  -- A uniformiser of the point below `v` has size `exp (-step v)` at `v`.
  let step (v : Place) := v.valueGroupGenerator N
  have step_pos (v) : 0 < step v := v.valueGroupGenerator_pos N
  let d (P) := ⨅ v : {v : Place // v.under N = P}, γ v / step v
  let D (η : ℝ) := Finsupp.indicator Z fun P _ ↦ d P + η
  let φ (η) (v : Place) := v.localHeight N (D η)
  have φ_eq (η v) : φ η v = if v.under N ∈ Z then (d (v.under N) + η) * step v else 0 := by
    by_cases v.under N ∈ Z <;> simp [φ, Place.localHeight, D, step, *]
  have φ_le (v) : φ 0 v ≤ γ v := by
    have le : d (v.under N) * step v ≤ γ v := (le_div_iff₀ (step_pos v)).1 <|
      ciInf_le_of_le ⟨0, forall_mem_range.2 fun u ↦ div_nonneg (nonneg u) (step_pos u).le⟩
        ⟨v, rfl⟩ le_rfl
    by_cases v.under N ∈ Z <;> simp [*]
  suffices large : ∀ η > 0, a ≤ (D η).degree / N.infinity.degree + η by
    -- Let `η` tend to zero: `φ 0` has degree at least `a`, and so has `γ ≥ φ 0`.
    have degree (η) : (D η).degree = ∑ P ∈ Z, (d P + η) :=
      Finsupp.sum_indicator_index _ (h := fun _ x ↦ x) fun _ _ ↦ rfl
    have le : a ≤ (D 0).degree / N.infinity.degree := by
      simp only [degree] at large ⊢
      simpa using le_apply_zero large
    exact (N.hasDegree (D 0)).lower.mono (neg_le_neg <| φ_le ·) (by simpa)
  -- Above each point `P` the raised coefficient exceeds `γ` at a place `u P`.
  intro η pos
  have exceeds (P) : ∃ u, u.under N = P ∧ γ u < (d P + η) * step u := by
    have := nonempty_subtype.2 (Place.under_surjective N P)
    simpa [div_lt_iff₀ (step_pos _)] using exists_lt_of_ciInf_lt (lt_add_of_pos_right (d P) pos)
  choose u under_u excess using exceeds
  -- For almost all `p` the degree of `φ η` nearly bounds that of the functions below it, and the
  -- raised coefficients bound `χ p` above `Z`. A place `u₀` off `Z` gives one more bound.
  have passes : ∀ᶠ p in primeUltrafilter, ∀ ψ, (∀ v w, Place.Agree S v w → ψ w ≤ φ η v) →
      (places (ConstantsMod p)).DegreeLE ψ ((D η).degree / N.infinity.degree + η) :=
    eventually_degreeLE hS (N.hasDegree (D η)).upper (by simpa)
  have bounds : ∀ᶠ p in primeUltrafilter,
      ∀ P ∈ Z, ∀ w, (u P).Agree S w → χ p w ≤ (d P + η) * step (u P) :=
    Z.eventually_all.2 fun P _ ↦ χ_le _ _ (excess P)
  obtain ⟨u₀, off⟩ := (Place.under_surjective N).exists.1 Z.exists_notMem
  -- It suffices to bound `q p` for such `p`.
  refine le_of_tendsto limit ?_
  filter_upwards [passes, bounds, χ_le u₀ _ (lt_add_one _), hχ]
    with p degree_le bound bound₀ degree_ge
  -- Replace `χ p` by `ψ`, which obeys the bounds at all powers of a place. It lies below `φ η`.
  obtain ⟨ψ, hψ : (places (ConstantsMod p)).DegreeGE ψ (q p),
      le_χ : ∀ w {c} (hc : 0 < c), c * ψ w ≤ χ p (w.rpow hc)⟩ :=
    exists_degreeGE_mul_le degree_ge
  refine hψ.le (degree_le ψ fun v w agree ↦ show ψ w ≤ φ η v from ?_)
  let P := v.under N
  by_cases mem : P ∈ Z
  · -- Above `Z` the place `u P` is a power `c` of `v` on `S`.
    let c := step (u P) / step v
    have v_pos := step_pos v
    have c_pos : 0 < c := div_pos (step_pos _) v_pos
    have power (a) (ha : a ∈ S) : log ((u P).abs a) = c * log (v.abs a) := by
      lift a to N.1 using subset a ha
      simp [Place.log_abs_eq_neg_ord_mul_valueGroupGenerator, under_u P, c, step, P, field]
    refine le_of_mul_le_mul_left ?_ c_pos
    calc c * ψ w ≤ (d P + η) * step (u P) :=
          (le_χ w c_pos).trans (bound P mem _ (agree.rpow c_pos power))
      _ = c * φ η v := by simp [φ_eq, c, P, mem, field]
  · -- Elsewhere `u₀` is each power `c` of `v` on `S`. Take `c = 1 / ε`, and let `ε` tend to zero.
    have power (c a) (ha : a ∈ S) : log (u₀.abs a) = c * log (v.abs a) := by
      simp [units v mem a ha, units u₀ off a ha]
    have small (ε) (pos : 0 < ε) : ψ w ≤ ε * (γ u₀ + 1) :=
      (inv_mul_le_iff₀ pos).1 ((le_χ w _).trans (bound₀ _ (agree.rpow (inv_pos.2 pos) (power _))))
    calc ψ w ≤ 0 * (γ u₀ + 1) := le_apply_zero small
      _ = φ η v := by simp [φ_eq, P, mem]

end GeometricField

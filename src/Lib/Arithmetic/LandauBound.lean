import Lib.Combinatorics.CardBound

/-!
# Sets with `O(N / √(log N))` elements in `[-N, N]`

This file develops the notion of a sparse set of values that is used for polynomials in two
variables. A set of rational numbers has a *Landau bound* (`Set.HasLandauBound`) if it has
`O(N / √(log N))` elements of absolute value at most `N`, as Landau proved for the sums of two
squares of integers.

The bound passes to subsets, finite unions and affine preimages, and a set with the bound misses
some natural number (`Set.HasLandauBound.not_range_natCast_subset`). So the complements of these
sets form a filter, `Filter.coLandau`, and a function whose range lacks the bound tends to it along
some ultrafilter (`Filter.exists_tendsto_coLandau`). For a set of positive integers closed under
divisors the bound follows from one for the sum of the reciprocals
(`Set.HasLandauBound.of_sq_sum_inv_le`), and it survives multiplication by all squares
(`Set.HasLandauBound.mul_sq`). So it is proved for the values of `x ^ 2 - Δ y ^ 2`, with `Δ` not a
square, in `Lib.Arithmetic.NormFormValues`. It is the conclusion of the counts in
`New.Corollaries.IntegerValues`.
-/

open Filter
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Set

variable {E F : Set ℚ}

/-- The set `E` has a Landau bound: for some `C` and all `N ≥ 2`, its elements of absolute value at
most `N` are finite in number, and at most `C N / √(log N)`. An example is the set of sums of two
squares of integers. -/
def HasLandauBound (E : Set ℚ) : Prop :=
  ∃ C : ℝ, ∀ N ≥ (2 : ℝ), {r ∈ E | |(r : ℝ)| ≤ N}.CardLE (C * N / √(Real.log N))

namespace HasLandauBound

/-- A subset of a set with a Landau bound has one. -/
theorem mono (h : F.HasLandauBound) (subset : E ⊆ F) : E.HasLandauBound := by
  obtain ⟨C, count⟩ := h
  exact ⟨C, fun N hN ↦ (count N hN).mono (fun _ hr ↦ ⟨subset hr.1, hr.2⟩) le_rfl⟩

/-- The union of two sets with a Landau bound has one. -/
theorem union (hE : E.HasLandauBound) (hF : F.HasLandauBound) : (E ∪ F).HasLandauBound := by
  obtain ⟨C, count⟩ := hE
  obtain ⟨C', count'⟩ := hF
  exact ⟨C + C', fun N hN ↦
    ((count N hN).union (count' N hN)).mono (sep_union ..).subset (le_of_eq (by ring))⟩

open Real in
/-- A set with `O(N ^ θ)` elements up to `N`, where `θ < 1`, has a Landau bound. -/
theorem of_cardLE_rpow {A θ : ℝ} (hA : 0 ≤ A) (hθ : θ < 1)
    (few : ∀ N ≥ (2 : ℝ), {r ∈ E | |(r : ℝ)| ≤ N}.CardLE (A * N ^ θ)) : E.HasLandauBound := by
  -- Let `θ = 1 - ε`. The factor `N ^ ε` pays for `√(log N)`.
  obtain ⟨ε, pos, rfl⟩ : ∃ ε > 0, θ = 1 - ε := ⟨1 - θ, by linarith, by ring⟩
  refine ⟨A / √(ε * 2), fun N hN ↦ (few N hN).mono le_rfl ?_⟩
  have N_pos : 0 < N := by linarith
  have log_pos : 0 < log N := log_pos (by linarith)
  calc A * N ^ (1 - ε) = A / √(ε * 2) * N / √(N ^ (ε * 2) / (ε * 2)) := by
        simp [rpow_sub N_pos, rpow_mul N_pos.le, (rpow_pos_of_pos N_pos ε).le, field]
    _ ≤ _ := by grw [← log_le_rpow_div N_pos.le (by positivity)]

/-- A finite set has a Landau bound. -/
theorem of_finite (finite : E.Finite) : E.HasLandauBound :=
  of_cardLE_rpow E.ncard.cast_nonneg one_pos fun _ _ ↦
    CardLE.mono ⟨finite, le_rfl⟩ (sep_subset ..) (by simp)

/-- A form of the bound for radii `R` that may be small: for every `s > 1`, the set has
`O((R + s) / √(log s))` elements of absolute value at most `R`. -/
theorem exists_cardLE_add (h : E.HasLandauBound) : ∃ C ≥ 0, ∀ s > 1, ∀ R ≥ 0,
    {r ∈ E | |(r : ℝ)| ≤ R}.CardLE (C * (R + s) / √(Real.log s)) := by
  -- Count up to the larger radius `N = 2 (R + s)`, which has `N ≥ 2` and `log N ≥ log s`.
  obtain ⟨C, count⟩ := h
  refine ⟨|C| * 2, by positivity, fun s hs R hR ↦ ?_⟩
  refine (count (2 * (R + s)) (by linarith)).mono (fun r ⟨mem, le⟩ ↦ ⟨mem, by linarith⟩) ?_
  have log_pos := Real.log_pos hs
  rw [mul_assoc]
  gcongr
  · exact le_abs_self C
  · linarith

/-- The preimage of a set with a Landau bound under `r ↦ c r + e`, where `c ≠ 0`, has a Landau
bound. -/
theorem preimage_affine (h : E.HasLandauBound) {c : ℚ} (hc : c ≠ 0) (e : ℚ) :
    {r | c * r + e ∈ E}.HasLandauBound := by
  -- If `|r| ≤ N`, then `|c r + e| ≤ K N`.
  obtain ⟨C, C_nonneg, count⟩ := h.exists_cardLE_add
  let K := |(c : ℝ)| + |(e : ℝ)|
  refine ⟨C * (K + 1), fun N hN ↦ ?_⟩
  have one_lt : 1 < N := by linarith
  have maps : MapsTo (c * · + e) {r | c * r + e ∈ E ∧ |(r : ℝ)| ≤ N}
      {r ∈ E | |(r : ℝ)| ≤ K * N} := by
    refine fun r ⟨mem, le⟩ ↦ ⟨mem, ?_⟩
    push_cast
    grw [abs_add_le, abs_mul, le, add_mul, ← le_mul_of_one_le_right (abs_nonneg (e : ℝ)) one_lt.le]
  have few := (count N one_lt (K * N) (by positivity)).of_injOn maps (by simp [InjOn, hc])
  exact few.mono subset_rfl (le_of_eq (by ring))

/-- If `E` has a Landau bound, so have the numbers with absolute value in `E`. -/
theorem preimage_abs (h : E.HasLandauBound) : {r | |r| ∈ E}.HasLandauBound := by
  have negative := h.preimage_affine (c := -1) (by simp) 0
  refine (h.union negative).mono fun r mem ↦ ?_
  obtain eq | eq := abs_choice r <;> simp_all

/-- If a set of natural numbers `m` has a Landau bound, so has the set of the numbers `m d²`. -/
theorem mul_sq {B : Set ℕ} (h : HasLandauBound (Nat.cast '' B)) :
    {r : ℚ | ∃ m ∈ B, ∃ d : ℕ, r = m * d ^ 2}.HasLandauBound := by
  -- It is enough to count the nonzero ones.
  refine .mono (.union ?_ (of_finite (finite_singleton 0))) (subset_sdiff_union _ {0})
  -- Let `N = s²`. If `m d² ≤ N`, then `d ≤ s` and `m ≤ s² / d²`. Count these `m` for each `d`.
  obtain ⟨C, C_nonneg, count⟩ := h.exists_cardLE_add
  refine ⟨3 * √2 * C, fun N hN ↦ ?_⟩
  obtain ⟨s, one_lt, rfl⟩ : ∃ s > 1, s ^ 2 = N :=
    ⟨√N, Real.lt_sqrt_of_sq_lt (by linarith), Real.sq_sqrt (by linarith)⟩
  let D := Finset.Ioo 0 (⌊s⌋₊ + 1)
  refine (CardLE.biUnion D fun d _ ↦
    (count s one_lt (s ^ 2 / d ^ 2) (by positivity)).image (· * (d : ℚ) ^ 2)).mono ?_ ?_
  · -- Each `m d² ≤ N` has been counted.
    rintro _ ⟨⟨⟨m, mem, d, rfl⟩, ne⟩, le⟩
    obtain ⟨m_pos, d_pos⟩ : 0 < m ∧ 0 < d := by simpa [pos_iff_ne_zero] using ne
    replace le : m * d ^ 2 ≤ s ^ 2 := by simpa using le
    have d_le : d ≤ s := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [le, Nat.one_le_cast (α := ℝ).2 m_pos]
    have m_le : m ≤ s ^ 2 / d ^ 2 := (le_div_iff₀ (by positivity)).2 le
    exact mem_biUnion (x := d) (by simp [D, d_pos, Nat.le_floor d_le])
      ⟨m, ⟨⟨m, mem, rfl⟩, by simpa using m_le⟩, rfl⟩
  · -- Add up the counts, using `∑ 1 / d² ≤ 2` and `log N = 2 log s`.
    calc ∑ d ∈ D, C * (s ^ 2 / d ^ 2 + s) / √(Real.log s)
        = C * (s ^ 2 * ∑ d ∈ D, (d ^ 2 : ℝ)⁻¹ + ⌊s⌋₊ * s) / √(Real.log s) := by
          simp [D, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
            div_eq_mul_inv (s ^ 2)]
      _ ≤ C * (s ^ 2 * 2 + s * s) / √(Real.log s) := by
          grw [sum_Ioo_inv_sq_le, Nat.floor_le (by positivity)]
          simp
      _ = 3 * √2 * C * s ^ 2 / √(Real.log (s ^ 2)) := by
          simp [field]
          ring

open Real in
/-- A set with a Landau bound does not contain all natural numbers. -/
theorem not_range_natCast_subset (h : E.HasLandauBound) : ¬ range (Nat.cast : ℕ → ℚ) ⊆ E := by
  -- For large `N` the set has at most `N` elements up to `N`, so it misses one of `0, …, N`.
  intro onto
  obtain ⟨C, count⟩ := h
  obtain ⟨N, hN, large⟩ : ∃ N ≥ 2, C ≤ √(log N) := ((eventually_ge_atTop 2).and
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually_ge_atTop C)).exists
  obtain ⟨finite, card_le⟩ : {r ∈ E | |(r : ℝ)| ≤ N}.CardLE N := by
    refine (count N hN).mono le_rfl ?_
    grw [large, mul_div_right_comm, div_self_le_one, one_mul]
  obtain ⟨n, le, notMem⟩ := finite.exists_natCast_notMem
  exact notMem ⟨onto (mem_range_self n), by simpa using (Nat.cast_le.2 le).trans card_le⟩

end HasLandauBound

end Set

/-! ### Chebyshev's method -/

section Chebyshev

open Finset

variable {B : Set ℕ} (zero : 0 ∉ B) (dvd_mem : ∀ n ∈ B, ∀ k, k ∣ n → k ∈ B)
include zero dvd_mem

/-- Let `B` be a set of positive integers that contains the divisors of its elements. Over the
`n ≤ Y` in `B`, the sum of `log n` is at most that of Chebyshev's function `ψ (Y / n)`. -/
theorem Chebyshev.sum_log_le_sum_psi (Y : ℝ) :
    ∑ n ∈ Ioc 0 ⌊Y⌋₊ with n ∈ B, Real.log n ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊ with n ∈ B, psi (Y / n) := by
  -- Write `log n = ∑ Λ e` over the divisors `e`. The indicator function `w` of `B` has
  -- `w n ≤ w (n / e)`, which leaves the Dirichlet convolution of `w` and `Λ`.
  let w : ArithmeticFunction ℝ := ⟨fun n ↦ if n ∈ B then 1 else 0, ite_eq_right zero⟩
  have w_apply (n : ℕ) : w n = if n ∈ B then 1 else 0 := rfl
  have le (n : ℕ) : w n * Real.log n ≤ (w * Λ) n := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun k e ↦ w k * Λ e,
      ← ArithmeticFunction.vonMangoldt_sum, mul_sum]
    gcongr with e he
    grind [Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)]
  calc _ = ∑ n ∈ Ioc 0 ⌊Y⌋₊, w n * Real.log n := by simp [sum_filter, w_apply]
    _ ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊, (w * Λ) n := sum_le_sum fun n _ ↦ le n
    _ = _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      simp [sum_filter, w_apply, psi, Nat.floor_div_natCast]

/-- **A criterion by Chebyshev's method.** Let `B` be a set of positive integers that contains the
divisors of its elements. If the sum of the reciprocals of its elements up to `N` has a square of at
most `C (1 + 1 / 2 + ⋯ + 1 / N)`, then `B` has a Landau bound. -/
theorem Set.HasLandauBound.of_sq_sum_inv_le {C : ℕ} (sq_le : ∀ N,
    (∑ n ∈ Finset.Ioc 0 N with n ∈ B, (n : ℝ)⁻¹) ^ 2 ≤ C * harmonic N) :
    HasLandauBound (Nat.cast '' B) := by
  -- Sum `L = 1 + log Y ≤ log n + Y / n` over the set `F` of the elements `n ≤ Y`. Both terms add up
  -- to `O(∑ Y / n)`, the first by Chebyshev's bound `ψ x ≤ K x`, and this is `O(Y √L)`.
  obtain ⟨K, K_nonneg, chebyshev⟩ : ∃ K ≥ (0 : ℝ), ∀ x ≥ 0, Chebyshev.psi x ≤ K * x :=
    ⟨_, by positivity, fun _ ↦ Chebyshev.psi_le_const_mul_self⟩
  refine ⟨(K + 1) * √C, fun Y hY ↦ ?_⟩
  let F := {n ∈ Finset.Ioc 0 ⌊Y⌋₊ | n ∈ B}
  let L := 1 + Real.log Y
  have log_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have split (n) (hn : n ∈ F) : L ≤ Real.log n + Y / n := by
    have pos : 0 < n := (Finset.mem_Ioc.1 (mem_filter.1 hn).1).1
    have le : Real.log (Y / n) ≤ Y / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at le
    linarith
  have sum_log_le : ∑ n ∈ F, Real.log n ≤ ∑ n ∈ F, K * (Y / n) :=
    (Chebyshev.sum_log_le_sum_psi zero dvd_mem Y).trans
      (sum_le_sum fun n _ ↦ chebyshev _ (by positivity))
  have sum_inv_le : ∑ n ∈ F, (n : ℝ)⁻¹ ≤ √(C * L) :=
    Real.le_sqrt_of_sq_le (by grw [sq_le, harmonic_floor_le_one_add_log Y (by linarith)])
  have count := calc #F * L
    _ ≤ ∑ n ∈ F, K * (Y / n) + ∑ n ∈ F, Y / n := by
        grw [← nsmul_eq_mul, card_nsmul_le_sum _ _ _ split, sum_add_distrib, sum_log_le]
    _ = (K + 1) * Y * ∑ n ∈ F, (n : ℝ)⁻¹ := by
        simp only [div_eq_mul_inv, ← mul_sum]
        ring
    _ ≤ (K + 1) * Y * (√C * (L / √L)) := by
        grw [Real.div_sqrt, sum_inv_le, Real.sqrt_mul C.cast_nonneg]
    _ = (K + 1) * √C * Y / √L * L := by ring
  have few : (F : Set ℕ).CardLE ((K + 1) * √C * Y / √L) :=
    ⟨F.finite_toSet, by simpa using le_of_mul_le_mul_right count (by positivity)⟩
  refine (few.image Nat.cast).mono ?_ (by gcongr; linarith)
  rintro _ ⟨⟨n, hn, rfl⟩, le⟩
  have pos : 0 < n := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hn zero)
  exact ⟨n, mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨pos, Nat.le_floor (by simpa using le)⟩, hn⟩, rfl⟩

end Chebyshev

/-! ### The filter of complements -/

/-- The filter on `ℚ` of the sets whose complement has a Landau bound. A statement holds along it if
it fails for `O(N / √(log N))` numbers of absolute value at most `N`. -/
def Filter.coLandau : Filter ℚ :=
  .comk Set.HasLandauBound (.of_finite Set.finite_empty) (fun _ h _ ↦ h.mono) fun _ h _ ↦ h.union

/-- The complement of a set with a Landau bound belongs to `coLandau`. -/
theorem Set.HasLandauBound.eventually_notMem {E : Set ℚ} (h : E.HasLandauBound) :
    ∀ᶠ r in coLandau, r ∉ E :=
  compl_mem_comk.2 h

/-- The complement of a finite set belongs to `coLandau`. -/
theorem Filter.coLandau_le_cofinite : coLandau ≤ cofinite := fun _ ↦ .of_finite

/-- If the set of values of `φ` on `S` has no Landau bound, then along some ultrafilter on `S` these
values leave each set with a Landau bound. -/
theorem Filter.exists_tendsto_coLandau {α : Type*} {φ : α → ℚ} {S : Set α}
    (many : ¬ (φ '' S).HasLandauBound) : ∃ 𝒰 : Ultrafilter α, Tendsto φ 𝒰 coLandau ∧ S ∈ 𝒰 := by
  have meets : Sᶜ ∉ comap φ coLandau := by rwa [compl_mem_comap, coLandau, compl_mem_comk]
  simpa [tendsto_iff_comap, Ultrafilter.compl_mem_iff_notMem] using mt mem_iff_ultrafilter.2 meets

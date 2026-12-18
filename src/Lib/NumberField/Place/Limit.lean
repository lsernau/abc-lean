import Lib.NumberField.Place.Degree
import Lib.NumberField.Place.LogBound
import Lib.Valuation.ZariskiRiemann.Ultraproduct

/-!
# Limits of places

This file turns statements about valuation rings into bounds that hold uniformly at all places. It
is used for Weil functions (`Lib.Scheme.SmoothProper.Weil`) and in `New.Curves.SharpMordell`
(`Ring.Disc`, `Family.Gauge`). Let `w m`, `m ∈ ℕ`, be places of fields of characteristic zero. Write
`|·|ₘ` for `w m`, and `Bₘ(N) = max (|N|ₘ, 1 / |N|ₘ)`. *Almost all* `m` means: for all `m` in a set
that belongs to a fixed nonprincipal ultrafilter `𝒰` on `ℕ`.

Main result (`exists_valuationSubring_of_isPlace`): the sequences with `|a m|ₘ ≤ Bₘ(N)` for almost
all `m`, where `N > 0` depends on the sequence, form a valuation ring of the ultraproduct of the
fields. Since `N` divides `m!` for large `m`, its members have `|a m|ₘ ≤ Bₘ(m!)` for almost all `m`.
To prove that for almost all `m` a bound by `Bₘ(m!)` holds at all places, suppose that it fails at a
place `w m`. A statement about all valuation rings, applied to this one, then gives a contradiction.
Averaged over the places, the error `log Bₘ(m!)` is at most `2 log m!` (`degreeLE_abs_log`).
-/

open AbsoluteValue Filter IsLocalRing NumberField Real Ultrafilter.Ultraproduct
open scoped Nat

noncomputable section

local notation "𝒰" => hyperfilter ℕ

/-- **The valuation ring of a sequence of places.** Let `w m` be places of fields of characteristic
zero, and put `Bₘ(N) = max (w m N, 1 / w m N)`, which is `exp |log (w m N)|`. Take the sequences `a`
for which some integer `N > 0` has `w m (a m) ≤ Bₘ(N)` for almost all `m`, along the ultrafilter
`𝒰`. Their classes form a valuation ring of the ultraproduct, of residue characteristic zero. Its
members have `w m (a m) ≤ Bₘ(m!)` for almost all `m`.

For example, let all fields be `ℚ`. If `w m` is the place of the `m`-th prime, the ring consists of
the sequences with `a m` integral at `w m` for almost all `m`. If all `w m` are one place, finite or
infinite, it consists of the sequences that are bounded at this place on some set in `𝒰`. -/
theorem exists_valuationSubring_of_isPlace {K : ℕ → Type} [∀ m, Field (K m)] [∀ m, CharZero (K m)]
    {w : ∀ m, AbsoluteValue (K m) ℝ} (hw : ∀ m, (w m).IsPlace) :
    ∃ W : ValuationSubring ((𝒰).Product K), CharZero (ResidueField W) ∧
      (∀ a, (𝒰).classOf a ∈ W ↔ ∃ N : ℕ+, ∀ᶠ m in 𝒰, w m (a m) ≤ exp |log (w m N)|) ∧
      ∀ a, (𝒰).classOf a ∈ W → ∀ᶠ m in 𝒰, w m (a m) ≤ exp |log (w m m !)| := by
  -- The bounds `s m N = max |N| |N|⁻¹` are multiplicative in `N`, and `s m 2` pays for a
  -- difference.
  let s (m N : ℕ) := exp |log (w m N)|
  choose v below using fun m ↦ (hw m).exists_liesOver ℚ
  have s_eq (m N) : s m N = exp |log ((v m).abs N)| := by
    simp [s, ← (below m).apply]
  have one_le (m N) : 1 ≤ s m N := one_le_exp (abs_nonneg _)
  have s_mul (m) (M N : ℕ+) : s m (M * N : ℕ+) = s m M * s m N := by
    simp only [s_eq, PNat.mul_coe, (v m).abs_log_abs_mul M.ne_zero N.ne_zero, exp_add]
  have sub_le (m) {a b B} (ha : w m a ≤ B) (hb : w m b ≤ B) : w m (a - b) ≤ s m 2 * B := by
    have two : 2 ^ (w m).arch ≤ s m 2 := by
      simpa [s_eq, (below m).arch_eq] using (v m).pow_arch_le_exp_abs_log_abs 2
    grw [(w m).sub_le_two_pow_arch_mul ha hb, two]
    exact (apply_nonneg ..).trans ha
  -- So the sequences within these bounds form a valuation ring `W`.
  let W := (𝒰).subringOfBalls (fun (N : ℕ+) m ↦ {a | w m a ≤ s m N})
    (total := ⟨1, fun m a ↦ by
      simpa [s] using (le_total (w m a) 1).imp_right inv_le_one_of_one_le₀⟩)
    (closed := fun M N ↦ ⟨2 * (M * N), fun m a ha b hb ↦ by
      simp only [Set.mem_ofPred_eq, s_mul] at ha hb ⊢
      exact ⟨by grw [map_mul, ha, hb, ← one_le m (2 : ℕ+), one_mul],
        sub_le m (by grw [ha, ← one_le m N, mul_one]) (by grw [hb, ← one_le m M, one_mul])⟩⟩)
  have mem_iff (a) : (𝒰).classOf a ∈ W ↔ ∃ N : ℕ+, ∀ᶠ m in 𝒰, w m (a m) ≤ s m N :=
    Ultrafilter.classOf_mem_subringOfBalls
  -- It contains `ℚ`, since the inverse of a denominator is bounded by the denominator.
  have rational (q : ℚ) : ↑q ∈ W := by
    have inv_mem : (𝒰).classOf (q.den : ∀ m, K m)⁻¹ ∈ W := (mem_iff _).2
      ⟨⟨_, q.pos⟩, .of_forall fun m ↦ by simp [s, exp_abs_log]⟩
    simpa [Rat.cast_def, div_eq_mul_inv, classOf_inv] using mul_mem (intCast_mem W q.num) inv_mem
  refine ⟨W, W.charZero_residueField_of_ratCast_mem rational, mem_iff, fun a mem ↦ ?_⟩
  -- The bound for `N` implies the bound for `m!` as soon as `N ≤ m`.
  obtain ⟨N, bounded⟩ := (mem_iff a).1 mem
  filter_upwards [bounded, Nat.hyperfilter_le_atTop (eventually_ge_atTop N.1)] with m bounded late
  show _ ≤ s m m !
  grw [bounded, s_eq, s_eq,
    (v m).abs_log_abs_le_of_dvd m.factorial_ne_zero (Nat.dvd_factorial N.pos late)]

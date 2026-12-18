import New.Zeta.HeightUpperBound.Tree.Defs

/-!
# The tree fills the digits below its level

This file shows, for the upper half of step 7, Castelnuovo–Severi for primes, that the tree (`Defs`)
reaches the roof `μ / ϖ` on the digits below its level; words are as in `Tree.Defs`, constants as in
`Parameters`. Think of the tree `y` as a function of digits `j` and parameters `μ > 0`. What it
*misses* of the roof `ω`, tested with a profile `a`, is like `∑ ∫ a (ω - y)₊ dμ / μ` (`missed`).

Main result (`missed_tree_le`, used in `Rigidity`): for `n` steps of weights `r s ≤ 1 / 2`, little
is missed below the level. On a short range of `μ` the tents of the steps are nearly constant. There
the missed mass moves along the digits like a random walk whose drift is half the tent
(`missed_step_le` in `Defs`). Steps create digits of `X + √-1 Y`, so the walk runs in sheared
coordinates `g` and tests the leaf `i` with the digits below `h + u i`, where a step of nonzero
tent raises `u` by `1 / 2` on `X + √-1 Y` and lowers it on `Y` (`exists_missed_digits_le`).
As `u²` has the mean `O(n)`, one count for all leaves costs `O(√n)` more digits; and for a profile
that is equal on all leaves the coordinates `g` do not matter (`digitFamily_const_comp` in
`Charts`). So `O(√n)` digits of the integer vector are missed (`missed_digits_le`). The missed
mass is subadditive, so the ranges add up.
-/

open Function Set MeasureTheory Discrete CatZeroCone NumberField ModP FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ : Type} [Fintype κ]
  [DecidableEq κ] {t l : ℕ} {S : HeightBoundParameters L} {r : ℕ → ℝ≥0} {a : DigitProfile}
  {x : CenteredFamily X (κ → ZMod (S.Q ^ l))}

namespace HeightBoundParameters

/-! ### One short range

The range is the interval of the `μ` with `y ≤ ϖ / μ < y + η`. It lies in the support
`(ϖ / Q ^ w, ϖ]` of the roof. It is short if `4 n η ≤ 1 / n`: then an error `η` on `n` digits in `n`
steps costs less than one digit. The *cut* at `h` is the test profile `D h`, one on the digits below
`h` for `μ` in the range. A family *misses* `N` digits if `missed` is `N ℓ`, where `ℓ` is the inner
product of one digit with the *roof* `μ / ϖ`. -/

section ShortRange

variable {y η : ℝ≥0} (hy : 1 ≤ y ∧ y + η ≤ S.Q ^ S.w)
include hy

-- The indicator `D h` of the digits below `h` on the range, the length `ℓ` of the range in the unit
-- `ϖ`, `K = √n`, and the unit `δ = ℓ / K` of the bounds; `K` digits on the range have the mass
-- `n δ`.
local notation "D" h:max => window (min ⌈(h : ℝ)⌉₊ (n S)) (ϖ S / (y + η)) (ϖ S / y)
local notation "ℓ" => (1 / y - 1 / (y + η) : ℝ)
local notation "K" => √(n S)
local notation "δ" => ℓ / K

theorem length_nonneg : 0 ≤ ℓ := by
  have := hy.1
  exact sub_nonneg.2 (by gcongr; simp)

/-- The range lies in the support of the roof. -/
theorem range_ends : S.lowerEnd S.w ≤ S.ϖ / (y + η) ∧ (S.ϖ / y : ℝ) ≤ S.ϖ :=
  ⟨div_le_div_of_nonneg_left S.ϖ.2 (by positivity [hy.1]) (mod_cast hy.2), div_le_self S.ϖ.2 hy.1⟩

theorem isSupportedIn_digits (h : ℝ) :
    (D h).IsSupportedIn S.roofBox :=
  (isSupportedIn_window ..).mono (min_le_right ..) (range_ends hy).1 (range_ends hy).2

/-- Where the cut `D h` is not zero (`j < n`, `j < h` and `y ≤ ϖ / μ < y + η`), the roof `ω = μ / ϖ`
is nearly `1 / y`: we have `ω ≤ 1 / y ≤ (1 + η / y) ω`. -/
theorem inv_mem_Icc_roof {h : ℝ} (j μ) (ne : (D h) j μ ≠ 0) :
    y⁻¹ ∈ Icc (S.roof j μ) ((1 + η / y) * S.roof j μ) := by
  obtain ⟨-, lower, upper⟩ := (isSupportedIn_window _ _ _).mem_box ne
  rw [← S.mul_roof_eq ((isSupportedIn_digits hy h).mem_box ne)] at lower upper
  -- Now `ϖ / (y + η) < ϖ ω ≤ ϖ / y`. Clear the denominators.
  have pos := S.ϖ_pos
  have := hy.1
  norm_cast at lower upper
  constructor <;> field_simp at lower upper ⊢
  · exact upper
  · exact lower.le

/-- Each digit on the range has the inner product `ℓ = ∫ dμ / ϖ` with the roof. -/
theorem logInner_digits (h : ℝ) : logInner (D h) S.roof = (min ⌈h⌉₊ S.n : ℕ) * ℓ := by
  rw [S.logInner_window_roof (min_le_right ..) (range_ends hy).1 (range_ends hy).2,
    max_eq_left (by simpa [mul_sub, div_eq_mul_inv] using mul_nonneg S.ϖ.2 (length_nonneg hy))]
  field [S.ϖ_pos.ne']

/-- Let `h' ≥ h - |u|`. The inner product (`logInner`) of the roof with the cut `D h`, the indicator
of the digits below `h` on the range, exceeds that with `D h'` by at most `δ (u² + 2 n)`, where
`δ = ℓ / √n`: at most `⌈|u|⌉ ≤ (u² + 2 n) / √n` digits are lost, each of inner product `ℓ`. -/
theorem logInner_digits_le {h h' u : ℝ} (le : h ≤ h' + |u|) :
    logInner (D h) S.roof - logInner (D h') S.roof ≤ δ * (u ^ 2 + 2 * S.n) := by
  have nonneg : 0 ≤ ℓ := length_nonneg hy
  have digits : ⌈h⌉₊ ≤ ⌈h'⌉₊ + ⌈|u|⌉₊ := (Nat.ceil_mono le).trans (Nat.ceil_add_le ..)
  have cut : min ⌈h⌉₊ S.n ≤ min ⌈h'⌉₊ S.n + ⌈|u|⌉₊ := by lia
  have quadratic : (⌈|u|⌉₊ : ℝ) ≤ (u ^ 2 + 2 * S.n) / K := by
    -- AM-GM: `2 |u| ≤ K + u² / K`, and `n / K = K`.
    have am_gm := two_mul_le_add_mul_sq (a := 1) (b := |u|) (one_pos.trans_le S.one_le_sqrt)
    rw [sq_abs, ← div_eq_inv_mul] at am_gm
    rw [add_div, mul_div_assoc, Real.div_sqrt]
    linarith [Nat.ceil_lt_add_one (abs_nonneg u), abs_nonneg u, S.one_le_sqrt]
  grw [logInner_digits hy, logInner_digits hy, cut, Nat.cast_add, add_mul, add_sub_cancel_left,
    quadratic, div_mul_comm]

/-- **Moving the cuts.** Test the coordinate `i` with the digits below `h i` in place of those below
`h' i`. What the family misses of the roof (`missed`) rises by at most the mass of
`((h i - h' i)² + 2 n) / √n` digits on each coordinate, a bound for the number of added digits. -/
theorem missed_digits_le_add (h h' : κ → ℝ) (g) : S.missed (fun i => D (h i)) x g ≤
    S.missed (fun i => D (h' i)) x g + ∑ i, δ * ((h i - h' i) ^ 2 + 2 * S.n) := by
  -- Pass through the cuts `b`, which lie below both.
  have chart := (S.hasIsometricDigits_cubePoint κ 8 X).linearEquiv_comp g
  have inside := isSupportedIn_digits hy
  let b (i) := D (min (h i) (h' i))
  have mono {h h' : ℝ} (le : h ≤ h') : D h ≤ D h' :=
    monotone_onLowDigits _ (min_le_min_right _ (Nat.ceil_mono le))
  have lowered (i) : h i ≤ min (h i) (h' i) + |h i - h' i| := by grind
  calc _ ≤ S.missed b x g + ∑ i, (logInner (D (h i)) S.roof - logInner (b i) S.roof) := by
        -- Raising the test from `b` costs at most the mass of the added digits.
        rw [Finset.sum_sub_distrib]
        exact chart.missedMass_le_add (fun _ => inside _) fun _ => mono (min_le_left ..)
    _ ≤ _ := by
        -- Lowering it from `h'` misses less, and few digits lie between `b` and `h`.
        gcongr with i
        · exact chart.missedMass_mono (fun _ => inside _) S.isSupportedIn_roof
            fun _ => mono (min_le_right ..)
        · exact logInner_digits_le hy (lowered i)

omit hy in
/-- Cuts at a distance of at most one differ by at most one digit. -/
theorem interlaced_digits {h h' : ℝ} (mem : h ∈ Icc h' (h' + 1)) : Interlaced (D h) (D h') :=
  have le : ⌈h'⌉₊ ≤ ⌈h⌉₊ := Nat.ceil_mono mem.1
  have le_succ : ⌈h⌉₊ ≤ ⌈h'⌉₊ + 1 := Nat.ceil_le.2 (by push_cast; linarith [Nat.le_ceil h', mem.2])
  interlaced_onLowDigits _ (by lia) (by lia)

variable (hr : ∀ t, (r t : ℝ) ≤ 2⁻¹) (short : 4 * S.n * η ≤ (S.n : ℝ)⁻¹)
include hr short

omit hr in
/-- **One step on a short range of `μ`**, where `y ≤ ϖ / μ < y + η` and `4 n η ≤ 1 / n`: the
recursion of the random walk. Let `M h` be what the family `x` misses of the roof `μ / ϖ` on the
digits below `h i` of the coordinates `g` (`missed`). Take its step of weight `r ≤ 1 / 2`, a family
on pairs `(X, Y)` of vectors, transferred to any modulus `q` (`clipped`). Test the digits below
`h i` of `g X + √-1 g Y` and below `h' i` of `g Y` (`stepCoords`), where `h' ≤ h ≤ h' + 1`, and
`h = h'` if `ρ = tent (r y) ∈ [0, 1]`, the instability of four lines of weight `r y`, is zero. The
step misses at most `(1 - ρ) M h + (1 + ρ) M h' + #κ δ`, where `δ = ℓ / √n` and `ℓ` is the mass of
one digit on the range. -/
theorem missed_step_digits_le {r : ℝ≥0} (hr : (r : ℝ) ≤ 2⁻¹) {h h' : κ → ℝ}
    (mem : ∀ i, h i ∈ Icc (h' i) (h' i + 1)) (stable : tent (r * y) = 0 → h = h') (g) (q : ℕ)
    [NeZero q] :
    let b := Sum.elim (fun i => D (h i)) fun i => D (h' i)
    let M (h : κ → ℝ) := S.missed (fun i => D (h i)) x g
    S.missed b (clipped (S.step r x) q) (S.stepCoords g) ≤
      (1 - tent (r * y)) * M h + (1 + tent (r * y)) * M h' + card κ * δ := by
  -- In the unit `k = 1 / y` the step has the weight `r y`, and `ω ≤ k ≤ (1 + η / y) ω` on the
  -- range.
  intro b M
  have nonneg : 0 ≤ ℓ := length_nonneg hy
  have y_pos := one_pos.trans_le hy.1
  let E : ℝ := (2 * (r * y : ℝ≥0) + 1) * ((η / y :) * profileInner b fun _ => S.roof)
  -- The error `E` is small: `r ≤ 1 / 2`, `1 ≤ y`, each of the `2 #κ` leaves is tested with at most
  -- `n` digits of mass `ℓ`, and `4 n η ≤ 1 / n ≤ 1 / √n`.
  have error := calc E
    _ ≤ (2 * (2⁻¹ * y) + y) * (η / y * (∑ _ : κ, S.n * ℓ + ∑ _ : κ, S.n * ℓ)) := by
        push_cast [E, b, profileInner, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          logInner_digits hy]
        -- Left are `1 ≤ y` and, on both halves, `min ⌈h⌉ n ≤ n`.
        gcongr
        · exact hy.1
        all_goals exact min_le_right ..
    _ = card κ * (4 * S.n * η * ℓ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        field
    _ ≤ card κ * (ℓ / S.n) := by grw [short, inv_mul_eq_div]
    _ ≤ card κ * δ := by
        -- `δ = ℓ / √n`, and `√n ≤ n`.
        grw [Real.sqrt_le_self_iff.2 (.inr (mod_cast S.n_pos))]
        linarith [S.one_le_sqrt]
  have weight : r * y * y⁻¹ = r := mul_inv_cancel_right₀ y_pos.ne' r
  calc _ ≤ (1 - tent (r * y)) * M h + (1 + tent (r * y)) * M h' + E := by
        -- This is `missed_step_le` for `x = r y`, `k = 1 / y`, `ε = η / y`, whose step has the
        -- weight `x k = r`. The tests lie in the box, are interlaced, and agree if the tent
        -- vanishes.
        simpa only [weight] using! missed_step_le g x (x := r * y) (k := y⁻¹)
          (isSupportedIn_digits hy <| h ·) (interlaced_digits <| mem ·)
          (fun _ => inv_mem_Icc_roof hy) (fun zero => by rw [stable zero]) q
    _ ≤ _ := by grw [error]

/-- **The random walk.** For weights `r s ≤ 1 / 2` there are coordinates `g` and real shifts `u i`
of mean square at most `t / 2` such that the tree, tested on the coordinate `i` with the digits
below `h + u i`, misses on average at most `((h - H)² + t + 2 n) / √n` digits of the roof for each
coordinate, where `H` is the level of the `t` steps at `y` and a digit has the mass `ℓ = √n δ`. In
the proof `u i` is a sum of moves `± 1 / 2`, one for each step with `tent ≠ 0`. By `missed_step_le`
a step averages the bound over a move of mean `-tent / 2`. -/
theorem exists_missed_digits_le (tree : S.IsTree r t x) : ∃ g, ∃ u : κ → ℝ,
    ∑ i, u i ^ 2 ≤ card κ * (t / 2) ∧ ∀ h, S.missed (fun i => D (h + u i)) x g ≤
      card κ * (δ * ((h - level r t y) ^ 2 + t + 2 * S.n)) := by
  have nonneg : 0 ≤ ℓ := length_nonneg hy
  induction tree with
  | @zero κ _ _ l =>
    -- The cut at `0` tests nothing; move it to `h`.
    refine ⟨.refl .., 0, by simp, fun h => ?_⟩
    have nothing : S.missed (fun _ : κ => D 0) (X := X) (q := S.Q ^ l) 0 = 0 := by
      rw [show (fun _ : κ => D 0) = (0 : ℝ≥0) • 0 by ext; simp [window_apply], missed, missedMass,
        digitFamily_smul]
      simp [profileInner, logInner]
    grw [missed_digits_le_add hy _ fun _ => 0, nothing]
    simp [level]
  | @succ t κ _ _ l x _ ih =>
    obtain ⟨g, u, spread, missed⟩ := ih
    -- The move `v` is `1 / 2`, or zero if the tent `ρ` vanishes.
    let ρ := tent (r t * y)
    obtain ⟨v, v_mem, drift, stable⟩ : ∃ v ∈ Icc (0 : ℝ) (1 / 2), ρ * v = ρ / 2 ∧ (ρ = 0 → v = 0) :=
      ⟨if ρ = 0 then 0 else 1 / 2, by split_ifs <;> simp [*, div_eq_mul_inv]⟩
    have variance : v ^ 2 ≤ 1 / 2 := by nlinarith [v_mem.1, v_mem.2]
    let u' := Sum.elim (v + u ·) (-v + u ·)
    let m : ℝ := card κ
    have doubles : card (κ ⊕ κ) = 2 * m := by simp [m, two_mul]
    refine ⟨S.stepCoords g, u', ?_, fun h => ?_⟩
    · -- The moves `± v` add `v²` to the mean square.
      calc ∑ i, u' i ^ 2 = 2 * (m * v ^ 2 + ∑ i, u i ^ 2) := by
            simp [u', add_sq, Finset.sum_add_distrib, m]
            ring
        _ ≤ _ := by
            push_cast [doubles]
            linear_combination 2 * m * variance + 2 * spread
    -- The step, tested with the cuts moved up on one half of the leaves and down on the other.
    let M (h) := S.missed (fun i => D (h + u i)) x g
    have halves : (fun i => D (h + u' i)) =
        Sum.elim (fun i => D (h + v + u i)) fun i => D (h + -v + u i) := by
      ext1 (i | i) <;> simp [u', add_assoc]
    -- Bound `M (h ± v)` by induction: with `w = h - level` the bounds are `F (w ± v)`.
    let w := h - level r t y
    let F (s : ℝ) := m * (δ * (s ^ 2 + t + 2 * S.n))
    have up : M (h + v) ≤ F (w + v) := add_sub_right_comm h v _ ▸ missed (h + v)
    have down : M (h + -v) ≤ F (w + -v) := add_sub_right_comm h (-v) _ ▸ missed (h + -v)
    have ρ_le : 0 ≤ 1 - (ρ : ℝ) := sub_nonneg.2 (tent_le_one _)
    -- If `w` moves to `w ± v` with the probabilities `(1 ∓ ρ) / 2`, the mean is `w - ρ / 2`, and
    -- the mean square exceeds its square by `v² - ρ² / 4 ≤ 1 / 2`.
    have walk : (1 - ρ) * (w + v) ^ 2 + (1 + ρ) * (w - v) ^ 2 ≤ 2 * (w - ρ / 2) ^ 2 + 1 := by
      linear_combination 2 * variance - 4 * w * drift + sq_nonneg (ρ : ℝ) / 2
    have rises : level r (t + 1) y = level r t y + ρ / 2 := Finset.sum_range_succ ..
    rw [doubles, rises, ← sub_sub, Nat.cast_succ]
    calc _ ≤ (1 - ρ) * M (h + v) + (1 + ρ) * M (h + -v) + m * δ :=
          halves ▸ missed_step_digits_le hy short (hr t)
            (fun i => ⟨by linarith [v_mem.1], by linarith [v_mem.2]⟩)
            (fun zero => by simp [stable zero]) g _
      _ ≤ (1 - ρ) * F (w + v) + (1 + ρ) * F (w + -v) + m * δ := by gcongr
      _ ≤ 2 * m * (δ * ((w - ρ / 2) ^ 2 + (t + 1) + 2 * S.n)) := by
          -- The terms `t + 2 n` agree.
          linear_combination m * δ * walk

/-- **One cut for all coordinates.** On a short range `y ≤ ϖ / μ < y + η`, test the tree of `n`
steps of weights `r s ≤ 1 / 2` with the digits below `level r n y + 3` on every coordinate of the
integer vector, without change of coordinates. It misses of the roof `μ / ϖ` (`missed`) at most
`1000 K = 1000 √n` digits, each of mass `ℓ`, for each coordinate; `1000` is a crude constant.
`missed_tree_le` adds this up over the ranges; the `3` is its `2` plus the rise of the level along
the range (`level_le`). -/
theorem missed_digits_le (tree : S.IsTree r S.n x) :
    S.missed (fun _ => D (level r S.n y + 3)) x ≤ card κ * (1000 * K * ℓ) := by
  obtain ⟨g, u, spread : ∑ i, u i ^ 2 ≤ card κ * (S.n / 2), walk⟩ :=
    exists_missed_digits_le hy hr short tree
  set h := level r S.n y + 3
  have nonneg : 0 ≤ ℓ := length_nonneg hy
  have one_le : (1 : ℝ) ≤ S.n := mod_cast S.n_pos
  calc _ = S.missed (fun _ => D h) x g := by
        -- Digit points of constant profiles do not depend on the coordinates.
        rw [missed, missed, missedMass_comp, missedMass_comp, digitFamily_const_comp,
          digitFamily_const_comp]
    _ ≤ S.missed (fun i => D (h + u i)) x g + δ * (∑ i, u i ^ 2 + card κ * (2 * S.n)) := by
        simpa [← Finset.mul_sum, Finset.sum_add_distrib] using
          missed_digits_le_add hy (fun _ => h) (h + u ·) g
    _ ≤ card κ * (δ * (3 ^ 2 + S.n + 2 * S.n)) +
          δ * (card κ * (S.n / 2) + card κ * (2 * S.n)) := by
        -- The walk at `h`, where `h - level = 3`, and the mean square of the shifts.
        grw [walk h, spread, add_sub_cancel_left]
    _ = card κ * (δ * (3 ^ 2 + 11 / 2 * S.n)) := by ring
    _ ≤ card κ * (δ * (1000 * S.n)) := by
        gcongr
        linarith
    _ = _ := by rw [div_mul_comm, mul_div_assoc, Real.div_sqrt]

omit hy in
/-- On the range `z = ϖ / μ ∈ [y, y + η)` the level exceeds its value at `y` by at most one. -/
theorem level_le {z : ℝ} (mem : z ∈ Ico (y : ℝ) (y + η)) : level r S.n z ≤ level r S.n y + 1 := by
  -- The tent is `2`-Lipschitz, and `r ≤ 1 / 2`.
  have moves (t) : (tent (r t * z) : ℝ) ≤ tent (r t * y) + η :=
    calc _ ≤ tent (r t * y) + 2 * (r t * (z - y)) := by
          grw [tent_le_add _ (r t * y), ← mul_sub, abs_of_nonneg (by bound [mem.1])]
      _ ≤ tent (r t * y) + 2 * (2⁻¹ * η) := by grw [mem.2, add_sub_cancel_left, hr t]
      _ = _ := by ring
  have small : (S.n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (mod_cast S.n_pos)
  calc level r S.n z
    _ ≤ ∑ t ∈ .range S.n, (tent (r t * y) + η : ℝ) / 2 := by grw [level, moves]
    _ = level r S.n y + S.n * η / 2 := by
        simp [level, add_div, Finset.sum_add_distrib, mul_div_assoc]
    _ ≤ level r S.n y + 1 := by linarith

end ShortRange

/-- **The tree reaches the weight `μ / ϖ` on the digits below its level.** Take a tree of `n` steps
with weights `r s ≤ 1 / 2`. Let `a ≤ roof` vanish on the digits from the level plus `2` on. Then
`∑ ∫ a (roof - tree)₊`, in the sense of `missed`, is at most `#κ · n / Q ^ (3 w)`, the square of a
negligible distance (`errorUnit`). -/
theorem missed_tree_le (tree : S.IsTree r S.n x) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹) (le : a ≤ S.roof)
    (low : ∀ j μ, a j μ ≠ 0 → j < level r S.n (S.ϖ / μ) + 2) :
    S.missed (fun _ => a) x ≤ S.errorUnit κ (3 * S.w) ^ 2 := by
  -- The points `y i = 1 + i η`, `i ≤ N`, divide the values `[1, Q ^ w)` of `ϖ / μ`.
  let η : ℝ≥0 := (4 * S.n ^ 2)⁻¹
  have short : 4 * S.n * η ≤ (S.n : ℝ)⁻¹ := le_of_eq (by simp [η, field])
  let y (i : ℕ) := 1 + i * η
  have succ (i) : y i + η = y (i + 1) := by simp [y, add_mul, add_assoc]
  let N := (S.Q ^ S.w - 1) * (4 * S.n ^ 2)
  have last : y N = S.Q ^ S.w := by
    simp [y, N, η, S.n_pos.ne', one_le_pow₀, Nat.one_le_iff_ne_zero, -mul_inv_rev]
  have hy {i} (mem : i ∈ Finset.range N) : 1 ≤ y i ∧ y i + η ≤ S.Q ^ S.w := by
    simp only [succ, ← last, y]
    grw [show i + 1 ≤ N from Finset.mem_range.1 mem]
    simp
  -- The tests `b i` of the ranges cover `a`.
  let h (i) := level r S.n (y i) + 3
  let b (i) := window (min ⌈h i⌉₊ S.n) (S.ϖ / (y i + η)) (S.ϖ / y i)
  have covered : a ≤ ∑ i ∈ .range N, b i := le_of_forall_ne_zero fun j μ ne => by
    obtain ⟨digit, lower, upper⟩ := (S.isSupportedIn_roof.of_le le).mem_box ne
    have pos := (S.lowerEnd_mem _).1.trans lower
    have ratio : S.ϖ / μ ∈ Ico (y 0 : ℝ) (y N) := by
      rw [last, show y 0 = 1 by simp [y]]
      exact ⟨(one_le_div pos).2 upper, (div_lt_comm₀ (by positivity) pos).1 lower⟩
    obtain ⟨i, mem, near⟩ : ∃ i ∈ Finset.range N, S.ϖ / μ ∈ Ico (y i : ℝ) (y i + η) := by
      simpa [← succ, -mem_Ico] using Ico_subset_biUnion_Ico N (y · : ℕ → ℝ) ratio
    -- The digit is below `level + 2 ≤ h i`, so `b i` is one there.
    have below : j < h i := by linarith [low j μ ne, level_le hr short near]
    have y_pos : (0 : ℝ) < y i := by positivity
    have in_range : μ ∈ Ioc (S.ϖ / (y i + η) : ℝ) (S.ϖ / y i) :=
      ⟨(div_lt_comm₀ pos (by positivity)).1 near.2, (le_div_comm₀ y_pos pos).1 near.1⟩
    calc a j μ ≤ (1 : DigitProfile) j μ := le_def.1 (le.trans S.roof_le_one) j μ
      _ ≤ b i j μ := by simp [b, window_apply, Nat.lt_ceil, below, digit, in_range.1, in_range.2]
      _ ≤ (∑ i ∈ .range N, b i) j μ := by
          grw [sum_apply, sum_apply, ← Finset.single_le_sum (fun _ _ => zero_le) mem]
  -- Add the bounds on the ranges, whose lengths have a sum below one.
  calc S.missed (fun _ => a) x
    _ ≤ ∑ i ∈ .range N, S.missed (fun _ => b i) x :=
        (S.hasIsometricDigits_cubePoint κ 8 X).missedMass_le_sum S.isSupportedIn_roof
          (fun _ mem _ => isSupportedIn_digits (hy mem) _) fun _ => by simpa using covered
    _ ≤ ∑ i ∈ .range N, card κ * (1000 * √S.n * (1 / y i - 1 / y (i + 1))) :=
        Finset.sum_le_sum fun i mem => succ i ▸ missed_digits_le (hy mem) hr short tree
    _ = card κ * (1000 * √S.n * (1 / y 0 - 1 / y N)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub' (1 / y · : ℕ → ℝ)]
    _ ≤ 1000 * (card κ * √S.n) := by
        grw [sub_le_self _ (by positivity)]
        simp [y, mul_left_comm]
    _ ≤ _ := S.mul_sqrt_le_errorUnit_sq κ

end HeightBoundParameters

end HeightUpperBound

import New.Zeta.PrimeSide.WindowStack
import New.Zeta.HeightUpperBound.Cut
import New.Zeta.HeightUpperBound.Rigidity

/-!
# The trapezoid as a maximum of tents

This file proves the upper bound for heights in the Castelnuovo–Severi inequality over the rational
integers, for a stack of windows, whose count of digits is a rounded multiple of the
trapezoid; `Jets` and `Integers` carry it to `𝓞 L`. A tree with the step
weights `r₀ ≤ r₁ ≤ …` is near the digit point of the weight `μ / ϖ` on the digits below its *level*,
half the sum of the chains of tents `tent (r_s / μ)` (`Rigidity`). In this head `r` and `μ` are
measured in the unit `a`, the lower end of the trapezoid; trees use the unit `ϖ = 2 q a`, in which
`r ≤ q` becomes `r / 2 q ≤ 1 / 2` (`TentPair.exists_level_near`). For `μ > 2 r / 5` the chain is one
tent over `[2 r / 3, 2 r]` with the peak `1` at `r`, linear in `1 / μ` on both sides, like the sides
of the trapezoid.

Idea: for `2 r / 3 ≤ r' ≤ r` the tents of `r` and `r'` are both linear in `1 / μ` between their
peaks, so suitable multiples of them add up to a side of the trapezoid there. So the trapezoid is
the maximum of finitely many such pairs and single tents (`exists_tentPair`): the weight `3 / 2`
serves `[1, 3 / 2]`, the weights `2, 3 / 2` serve `[3 / 2, 2]`, the weights `r, 2 r / 3` serve
`[2 r / 3, r]` on the top, and the weight `q` serves `[q, 2 q]`. A threshold (`Cut`) for the weight
of a tree is one for `μ`, as the weight is proportional to `μ`. So keep the excess over the weight
at `μ = 2 r / 5`, `r` the larger of the pair, which removes the other tents; then add, and cut the
sum off at one. This gives the main result, `exists_heightLEMainTerm_windowStack_int`. `Jets` also
needs *stairs* (`exists_stairs_windowStack`); the proof adds up the stacks of fewer windows.
-/

open Function Set NumberField Mellin ModP FiltrationCone ModP.DigitProfile
open scoped NNReal

noncomputable section

namespace HeightUpperBound

/-- A sum of two tents under the trapezoid `φ = trapezoid q`, in the variable `u = 1 / μ`, in which
all these functions are piecewise linear. For `0 ≤ x ≤ 5 / 2` the function `tent x` rises from `0`
at `1 / 2` to `1` at `1` and falls to `0` at `3 / 2` (`coe_tent_of_mem`). The data are weights
`r' ≤ r` and coefficients `c`, `c'` such that `c tent (r u) + c' tent (r' u)` is at most `φ` for
`r u ≤ 5 / 2`, with equality for `u` in a set `I`. -/
structure TentPair (q : ℝ) where
  /-- The larger weight. -/
  r : ℝ
  /-- The smaller weight. -/
  r' : ℝ
  /-- The coefficient of the tent with the peak at `μ = r`. -/
  c : ℝ
  /-- The coefficient of the tent with the peak at `μ = r'`. -/
  c' : ℝ
  /-- The values of `u = 1 / μ` at which the trapezoid is reached. -/
  I : Set ℝ
  /-- The sizes that a tree allows; and `I` has `μ ≥ 2 r / 3`, where the larger tent begins. -/
  bounds : r ≤ q ∧ r' ∈ Icc 0 r ∧ 0 ≤ c ∧ 0 ≤ c' ∧ c + c' ≤ 2 ∧ ∀ u ∈ I, r * u ≤ 3 / 2
  /-- The sum lies below the trapezoid, and reaches it on `I`. -/
  compare u : 0 < u → r * u ≤ 5 / 2 → letI y := c * tent (r * u) + c' * tent (r' * u)
    y ≤ trapezoid q u⁻¹ ∧ (u ∈ I → y = trapezoid q u⁻¹)

/-- **The trapezoid is a maximum of finitely many pairs of tents.** For `q ≥ 3` there are finitely
many pairs (`TentPair`) such that at each `μ = 1 / u ≥ 1` one of them reaches the trapezoid. -/
theorem exists_tentPair {q : ℝ} (hq : 3 ≤ q) : ∃ (N : ℕ) (P : ℕ → TentPair q),
    ∀ u ∈ Ioc 0 1, ∃ i < N, u ∈ (P i).I := by
  -- The trapezoid is `2 - 2 u` on its rising side, `1` on the top, `2 q u - 1` on its falling side.
  -- Each comparison with tents is one of piecewise linear functions, checked piece by piece.
  have sides (u : ℝ) : trapezoid q u⁻¹ = max (min 2 (2 * (q * u)) - max 1 (2 * u)) 0 := by
    simp [trapezoid, mul_max_of_nonneg, mul_min_of_nonneg, mul_sub]
  have wide {u : ℝ} (pos : 0 < u) : 3 * u ≤ q * u := by gcongr
  -- For `1 ≤ μ ≤ 3 / 2`: `2 / 3 (3 - 3 u) = 2 - 2 u`.
  let rise : TentPair q := ⟨3 / 2, 0, 2 / 3, 0, Icc (2 / 3) 1, by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind), sides]
    grind [wide pos]⟩
  -- For `3 / 2 ≤ μ ≤ 2`: `4 / 5 (3 - 4 u) + 2 / 5 (3 u - 1) = 2 - 2 u`.
  let shoulder : TentPair q :=
    ⟨2, 3 / 2, 4 / 5, 2 / 5, Icc (1 / 2) (2 / 3), by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind), coe_tent_of_mem (by grind), sides]
    grind [wide pos]⟩
  -- For `μ ≥ q` one tent is the falling side `2 q u - 1`, and then zero.
  let fall : TentPair q := ⟨q, 0, 1, 0, {u | q * u ≤ 1}, by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind [wide pos]), sides]
    grind [wide pos]⟩
  -- For `2 r / 3 ≤ μ ≤ r`: `2 / 3 (3 - 2 r u) + (4 r u / 3 - 1) = 1`. These intervals, for
  -- `r = r i`, cover the top `[2, q]`.
  let r (i : ℕ) : ℝ := min (i + 3) q
  have r_mem (i) : r i ∈ Icc 3 q := ⟨le_min (by simp) hq, min_le_right ..⟩
  let flat (i) : TentPair q :=
    ⟨r i, 2 / 3 * r i, 2 / 3, 1, {u | r i * u ∈ Icc 1 (3 / 2)}, by grind, fun u pos le => by
    have lower : 3 * u ≤ r i * u := by grw [(r_mem i).1]
    have upper : r i * u ≤ q * u := by grw [(r_mem i).2]
    rw [coe_tent_of_mem (by grind), coe_tent_of_mem (by grind), sides]
    grind⟩
  refine ⟨⌈q⌉₊ + 3, fun | 0 => rise | 1 => shoulder | 2 => fall | i + 3 => flat i,
    fun u ⟨pos, upper⟩ => ?_⟩
  obtain h₀ | h₀ := le_total (2 / 3) u
  · exact ⟨0, by omega, h₀, upper⟩
  obtain h₁ | h₁ := le_total (1 / 2) u
  · exact ⟨1, by omega, h₁, h₀⟩
  obtain h₂ | h₂ := le_total (q * u) 1
  · exact ⟨2, by omega, h₂⟩
  -- On the top take `i + 2 = ⌊μ⌋`, so that `1 ≤ (i + 3) u ≤ 1 + u ≤ 3 / 2`.
  let i := ⌊1 / u - 2⌋₊
  have low : (i + 2) * u ≤ 1 := by
    rw [← le_div_iff₀ pos, ← le_sub_iff_add_le]
    exact Nat.floor_le (sub_nonneg.2 ((le_div_iff₀ pos).2 (by linarith)))
  have high : 1 < (i + 3) * u :=
    (div_lt_iff₀ pos).1 (by linarith [Nat.lt_floor_add_one (1 / u - 2)])
  have lt : (i : ℝ) < ⌈q⌉₊ := by nlinarith [Nat.le_ceil q]
  have mem : r i * u ∈ Icc 1 (3 / 2) := by
    rw [min_mul_of_nonneg _ _ pos.le]
    exact ⟨le_min high.le h₂, min_le_of_left_le (by linarith)⟩
  exact ⟨i + 3, by simpa using lt, mem⟩

/-- **Levels made of two tents.** The *level* of `n` weights `r s` at `x` is half the sum of the
`tent (r s · x)` (`level`); it is read at `x = 2 q u`, as trees have a unit `2 q` times larger. Let
`4 h ≤ n`. The level of some increasing weights `r s ≤ 1 / 2` is within one of `h` times the
sum `c tent (r u) + c' tent (r' u)` of the pair `P`: take `⌊2 h c⌋` weights `r / 2 q`, `⌊2 h c'⌋`
weights `r' / 2 q`, and zero for the others. -/
theorem TentPair.exists_level_near {q : ℝ} {h n : ℕ} (P : TentPair q) (q_pos : 0 < q)
    (hn : 4 * h ≤ n) : ∃ r : ℕ → ℝ≥0, Monotone r ∧ (∀ s, (r s : ℝ) ≤ 2⁻¹) ∧
      ∀ u, |level r n (2 * q * u) - h * (P.c * tent (P.r * u) + P.c' * tent (P.r' * u))| ≤ 1 := by
  -- The `n` steps form three blocks, of the weights `0`, `r'`, `r`.
  obtain ⟨r_le : P.r ≤ q, ⟨nonneg, le⟩, hc, hc', add_le : P.c + P.c' ≤ 2, -⟩ := P.bounds
  let k (c : ℝ) := ⌊2 * h * c⌋₊
  have k_le {c} (hc : 0 ≤ c) : k c ≤ 2 * h * c := Nat.floor_le (by positivity)
  have fits : k P.c' + k P.c ≤ n := by
    rify at hn ⊢
    linarith [k_le hc, k_le hc', mul_le_mul_of_nonneg_left add_le h.cast_nonneg]
  obtain ⟨i, rfl⟩ := le_iff_exists_add'.1 fits
  let unit (r : ℝ) := (r / (2 * q)).toNNReal
  have unit_le : unit P.r' ≤ unit P.r := Real.toNNReal_mono (by grw [le])
  have half : unit P.r ≤ 2⁻¹ := by
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by positivity)]
    simpa using r_le
  let r (s : ℕ) := if s < i then 0 else if s < i + k P.c' then unit P.r' else unit P.r
  -- The three values grow: `0 ≤ unit r' ≤ unit r ≤ 1 / 2`.
  have mono : Monotone r := fun _ _ _ => by grind [zero_le]
  have r_le (s) : r s ≤ unit P.r := by grind [zero_le]
  refine ⟨r, mono, fun s => mod_cast (r_le s).trans half, fun u => ?_⟩
  have arg {r : ℝ} (nonneg : 0 ≤ r) : unit r * (2 * q * u) = r * u := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field
  have idle : (tent 0 : ℝ) = 0 := by simpa using coe_tent_of_mem (x := 0) (by norm_num)
  -- Sum the three blocks; on each the term is constant.
  set H := level r _ _
  have blocks : H = (k P.c * tent (P.r * u) + k P.c' * tent (P.r' * u)) / 2 := by
    simp only [H, level, Finset.sum_range_add]
    simp [Finset.sum_range, r, idle, arg nonneg, arg (nonneg.trans le)]
    ring
  -- Rounding moves each block by at most half a tent.
  have loss {c} (hc : 0 ≤ c) (x) : |(k c - 2 * h * c) * tent x| ≤ 1 := by
    grw [abs_mul, Nat.abs_floor_sub_le (by positivity), NNReal.abs_eq, tent_le_one]
    simp
  calc _ = |((k P.c - 2 * h * P.c) * tent (P.r * u) +
          (k P.c' - 2 * h * P.c') * tent (P.r' * u)) / 2| := by
        rw [blocks]
        congr 1
        ring
    _ ≤ (1 + 1) / 2 := by grw [abs_div, abs_two, abs_add_le, loss hc, loss hc']
    _ = 1 := by norm_num

/-! ### Stacks below the trapezoid -/

namespace HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {S : HeightBoundParameters L} {q a : ℝ} {h : ℕ}

/-- **The excess of `c μ / ϖ` over a threshold.** Let the weight `μ / ϖ` on `(ϖ / Q ^ w, ϖ]`
(`slope`), put on the digits `j < f μ`, obey `HeightLEMainTerm` (height at most the main term, up to
errors proportional to `C`) on integer vectors up to `Q ^ (R + 8 n)`. Let `c ≥ 0` be a factor and
`θ ≥ 0` a threshold. Then some weights `b j μ` obey the bound with the constant `5 c C` on integer
vectors up to `Q ^ (R + 7 n)`; the factor `5` and the loss of `Q ^ n` are the cost of
`HeightLEMainTerm.cut`. They vanish unless `j < f μ` and `θ < c μ / ϖ`, and are at least one if
`j < f μ`, `θ + 1 ≤ c μ / ϖ` and `μ ∈ (ϖ / Q ^ w, ϖ]`. -/
theorem HeightLEMainTerm.exists_cut_slope {ι : Type} [Fintype ι] {f hf C}
    (h : S.HeightLEMainTerm X C (fun _ : ι => S.slope • ofCount f hf) (houseBall (S.cubeSide 8) ⊥))
    (c θ : ℝ≥0) : ∃ b : DigitProfile,
      S.HeightLEMainTerm X (5 * (c * C)) (fun _ : ι => b) (houseBall (S.cubeSide 7) ⊥) ∧
      (∀ j μ, b j μ ≠ 0 → j < f μ ∧ θ < c * (μ / S.ϖ)) ∧
      ∀ j, ∀ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ, j < f μ → θ + 1 ≤ c * (μ / S.ϖ) → 1 ≤ b j μ := by
  -- Take for `b` the excess of `c μ / ϖ` over `θ` on these digits.
  let b := (c • S.slope • ofCount f hf).excessOver (θ • 1)
  have value (j μ) : (b j μ : ℝ) =
      if j < f μ ∧ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ then max (c * (μ / S.ϖ) - θ) 0 else 0 := by
    -- Off these digits or this interval the value is `max (-θ) 0 = 0`.
    by_cases digit : j < f μ <;> by_cases mem : μ ∈ Ioc (S.lowerEnd S.w) S.ϖ <;>
      simp [b, ofCount_apply, NNReal.coe_sub_def, slope_apply, digit, mem, -mem_Ioc]
  refine ⟨b, ?_, fun j μ ne => ?_, fun j μ mem lt le => ?_⟩
  · -- Cut in the given coordinates, `T = 1`.
    simpa using! (((h.smul c).mono le_rfl (image_id _).le).cut θ (by norm_num) (T := 1)).2
  · -- A nonzero value is of the first kind, with a positive difference.
    rw [← NNReal.coe_ne_zero, value, ite_ne_right_iff] at ne
    exact ⟨ne.1.1, by simpa using ne.2⟩
  · rw [← NNReal.one_le_coe, value, ite_eq_left ⟨lt, mem⟩]
    exact le_max_of_le_left (by linarith)

variable (X) in
/-- **One pair of tents under the count of windows.** The letters `Q`, `n`, `ϖ` and `R = w n` are
the constants of `S` (`HeightBoundParameters`). Let `q ≥ 2`, `ϖ = 2 q a`, `2 q ≤ Q` and `4 h ≤ n`.
Let `g μ` be the number of the `h` intervals `(l, q l]`, `l = 2 h a / k` with `h < k ≤ 2 h`, that
contain `μ` (`windowCount`). For a pair of tents `P` (`TentPair`) some weights `b j μ` obey
`HeightLEMainTerm` (height at most the main term, up to errors proportional to a constant) on
integer vectors up to `cubeSide 7 = Q ^ (R + 7 n)` with `m` coordinates, `2 ^ n ∣ m`. They vanish
for `j ≥ g μ`, and are at least one for `j < g μ` if `a / μ ∈ P.I`, where the sum of the pair
reaches the trapezoid. The constant is the `10 ^ 4` of a tree (`Rigidity`), times `5 q` for the unit
`2 a / 5 = ϖ / 5 q` and `5` for the cut (`exists_cut_slope`). -/
theorem exists_heightLEMainTerm_tentPair {q : ℝ≥0} (P : TentPair q) (hq : (2 : ℝ) ≤ q)
    (le_Q : 2 * (q : ℝ) ≤ S.Q) (ha : S.ϖ = 2 * q * a) (hn : 4 * h ≤ S.n) {ι : Type} [Fintype ι]
    (dvd : 2 ^ S.n ∣ Fintype.card ι) : let g (μ) := windowCount q h (μ / a)
    ∃ b : DigitProfile, S.HeightLEMainTerm X (5 * (5 * q * 10 ^ 4)) (fun _ : ι => b)
        (houseBall (S.cubeSide 7) ⊥) ∧
      (∀ j μ, g μ ≤ j → b j μ = 0) ∧ ∀ j μ, j < g μ → a / μ ∈ P.I → 1 ≤ b j μ := by
  intro g
  obtain ⟨-, ⟨nonneg, le_r⟩, hc, hc', -, under_tent⟩ := P.bounds
  have pos : 0 < a := pos_of_mul_pos_right (ha ▸ NNReal.coe_pos.2 S.ϖ_pos) (by positivity)
  -- The count `g` is `h φ` rounded. Round `h y`, for the sum `y` of the pair, in the same way.
  let y (μ) := P.c * tent (P.r * (a / μ)) + P.c' * tent (P.r' * (a / μ))
  let f (μ) := if μ / a ≤ 2 then ⌈h * y μ⌉₊ else ⌊h * y μ⌋₊
  have hf : Measurable f :=
    .ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  -- For `μ ≥ 2 r a / 5` we have `y ≤ φ`, with equality on `I`; so the same holds for `f` and `g`.
  have compare {μ} (μ_pos : 0 < μ) (top : P.r * (a / μ) ≤ 5 / 2) :
      f μ ≤ g μ ∧ (a / μ ∈ P.I → f μ = g μ) := by
    obtain ⟨below, equal⟩ :
        y μ ≤ trapezoid q (μ / a) ∧ (a / μ ∈ P.I → y μ = trapezoid q (μ / a)) := by
      simpa only [inv_div] using P.compare (a / μ) (by positivity) top
    simp only [f, g, windowCount_eq hq]
    exact ⟨by split_ifs <;> gcongr, fun reaches => by rw [equal reaches]⟩
  -- Both `f` and the level of some tree are within one of `h y`. So the weight `μ / ϖ` on the
  -- digits below `f` obeys the bound.
  obtain ⟨r, mono, hr, outline⟩ := P.exists_level_near (by positivity) hn
  have close (μ) : |level r S.n (S.ϖ / μ) - f μ| ≤ 2 := by
    have level_near : |level r S.n (S.ϖ / μ) - h * y μ| ≤ 1 := by
      simpa only [ha, mul_div_assoc] using outline (a / μ)
    have rounded : |h * y μ - f μ| ≤ 1 := by
      unfold f
      split_ifs
      · exact Nat.abs_sub_ceil_le (by positivity)
      · exact Nat.abs_sub_floor_le (by positivity)
    grw [abs_sub_le _ (h * y μ), level_near, rounded, one_add_one_eq_two]
  have tree := heightLEMainTerm_slope_smul_ofCount X mono hr hf close dvd
  -- Times `5 q` the weight is `μ / d` for `d = 2 a / 5`. Keep its excess over `r`, above `μ = r d`.
  have weight (μ) : (5 * q :) * (μ / S.ϖ) = 5 / 2 * (μ / a) := by
    push_cast [ha]
    field
  obtain ⟨b, bound, support, large⟩ := tree.exists_cut_slope (5 * q) ⟨P.r, nonneg.trans le_r⟩
  simp only [weight] at support large
  refine ⟨b, bound, fun j μ le => by_contra fun ne => ?_, fun j μ lt reaches => ?_⟩
  · -- If `b j μ ≠ 0`, then `μ` lies above the cut, so `j < f μ ≤ g μ`.
    obtain ⟨lt, high : P.r < 5 / 2 * (μ / a)⟩ := support j μ ne
    have μ_pos : 0 < μ := (div_pos_iff_of_pos_right pos).1 (by linarith)
    have top : P.r * (a / μ) ≤ 5 / 2 := by
      rw [← inv_div, mul_inv_le_iff₀ (by positivity)]
      exact high.le
    have under : f μ ≤ g μ := (compare μ_pos top).1
    omega
  -- Where the pair reaches the trapezoid, `f = g` and `r a ≤ 3 μ / 2`; so `(r + 1) d ≤ μ`.
  obtain ⟨lower : a < μ, upper : μ ≤ S.ϖ⟩ := ha ▸ support_windowCount hq pos lt.ne_zero
  have μ_pos := pos.trans lower
  have far : P.r * (a / μ) ≤ 3 / 2 := under_tent _ reaches
  have same : f μ = g μ := (compare μ_pos (by linarith)).2 reaches
  have room : P.r + 1 ≤ 5 / 2 * (μ / a) := by
    rw [← inv_div, mul_inv_le_iff₀ (by positivity)] at far
    linarith [(one_lt_div pos).2 lower]
  have low_end : S.ϖ / S.Q ^ S.w ≤ a := by
    grw [← le_self_pow₀ (mod_cast S.Q.pos) (by linarith [S.three_le_w]), ← le_Q, ha,
      mul_div_cancel_left₀ _ (by positivity)]
  exact large j μ ⟨low_end.trans_lt lower, upper⟩ (lt.trans_eq same.symm) room

variable (X) in
/-- **The height bound for a stack of windows, over `ℤ`.** Fix `q ≥ 3`. There is a `C` as follows.
Let `ϖ = 2 q a`, `2 q ≤ Q` and `4 h ≤ n`. Put the weight one on as many digits at `μ` as there are
intervals `(l, q l]`, `l = 2 h a / k` with `h < k ≤ 2 h`, that contain `μ` (`windowStack`), for
each of `m` coordinates, `2 ^ n ∣ m`. These weights obey the height bound
`HeightLEMainTerm` on integer vectors up to `Q ^ (R + 6 n)`. -/
theorem exists_heightLEMainTerm_windowStack_int (hq : 3 ≤ q) : ∃ C : ℝ≥0,
    ∀ {S : HeightBoundParameters L} {a : ℝ} {h : ℕ} {ι : Type} [Fintype ι], 2 * q ≤ S.Q →
      S.ϖ = 2 * q * a → 4 * h ≤ S.n → 2 ^ S.n ∣ Fintype.card ι →
      S.HeightLEMainTerm X C (fun _ : ι => windowStack q a h) (houseBall (S.cubeSide 6) ⊥) := by
  -- The profiles `b i` of the pairs `P i` cover the stack.
  obtain ⟨N, P, reach⟩ := exists_tentPair hq
  have two_le : 2 ≤ q := by linarith
  lift q to ℝ≥0 using by linarith
  refine ⟨5 * (N * (5 * (5 * q * 10 ^ 4))), ?_⟩
  intro S a h ι _ le_Q ha hn dvd
  -- Each `b i` obeys the bound (`priced`), vanishes above the count (`off`), and is at least one
  -- below it where `P i` reaches the trapezoid (`large`).
  choose b priced off large using
    fun i => exists_heightLEMainTerm_tentPair X (P i) two_le le_Q ha hn dvd
  refine heightLEMainTerm_of_cover (by norm_num) (fun i _ => priced i)
    (indicator := fun _ _ _ => by grind [ofCount_apply])
    (inside := fun i _ _ j μ zero => off i j μ (by simpa [ofCount_apply] using zero))
    (cover := fun _ j μ one => ?_)
  -- At `μ > a` some pair reaches the trapezoid.
  have lt : j < windowCount q h (μ / a) := by simpa [ofCount_apply] using one
  have pos : 0 < a := pos_of_mul_pos_right (ha ▸ NNReal.coe_pos.2 S.ϖ_pos) (by positivity)
  have lower : a < μ := (support_windowCount two_le pos lt.ne_zero).1
  have μ_pos := pos.trans lower
  obtain ⟨i, i_lt, reaches⟩ := reach (a / μ) ⟨by positivity, (div_le_one μ_pos).2 lower.le⟩
  exact ⟨i, i_lt, large i j μ lt reaches⟩

/-- **The stairs of a stack.** Let `q ≥ 2` and `h ≤ n`, and let `w` be the stack of `h` windows
(`windowStack`). Let the stacks of fewer windows obey `HeightLEMainTerm` with the constant `C`.
Then some `Γ ≤ n w`, the *stairs* that `Jets` asks for, has `w (j + 1) + Γ (j + 1) ≤ Γ j` for all
`j` and obeys the bound with the constant `n C`. The proof takes the sum of those stacks. -/
theorem exists_stairs_windowStack {ι : Type} [Fintype ι] {C B} (hq : 2 ≤ q) (hn : h ≤ S.n)
    (priced : ∀ t < h, S.HeightLEMainTerm X C (fun _ : ι => windowStack q a t) B) :
    letI w := windowStack q a h
    ∃ Γ, Interlaced (w + Γ) Γ ∧ Γ ≤ (S.n : ℝ≥0) • w ∧
      S.HeightLEMainTerm X (S.n * C) (fun _ : ι => Γ) B := by
  -- The stacks rise from zero to `w` by interlaced steps, and the bound passes to sums.
  let Γ := ∑ t ∈ .range h, windowStack q a t
  have zero : windowStack q a 0 = 0 := by
    ext
    simp [ofCount_apply, windowCount]
  obtain ⟨stairs, le : Γ ≤ (h : ℝ≥0) • windowStack q a h⟩ :=
    interlaced_add_sum_range zero (interlaced_windowStack hq) h
  have sum : S.HeightLEMainTerm X (h * C) (fun _ : ι => Γ) B := by
    simpa [Γ, Finset.sum_fn] using
      HeightLEMainTerm.sum fun t mem => priced t (Finset.mem_range.1 mem)
  exact ⟨Γ, stairs, le.trans (smul_le_smul_of_nonneg_right (mod_cast hn) zero_le),
    sum.mono (by gcongr)⟩

end HeightBoundParameters

end HeightUpperBound

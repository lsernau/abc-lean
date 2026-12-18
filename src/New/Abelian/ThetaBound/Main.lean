import New.Abelian.ThetaBound.Szpiro
import New.Vojta.Inequality.LogJacobianBound

/-!
# The height of theta nulls is bounded by the discriminant

This file proves the *theta bound*, the one with the smaller slope of the two bounds in step 14 of
the overview (the other is in `New.Abelian.ThetaBound.Szpiro`); `FaltingsHeight.Main` rests on it.
Let `y` be the *theta nulls* of level `M = largeThetaLevel (g + n)` of a `g × g` period matrix: the
theta constants with characteristics `c / M`. Let the projective point `y` be defined over a number
field of degree `d` and log root discriminant `δ`. Then
`(2 - 1 / (n + 1)) h(y) ≤ (g / 2) δ + C`, with `C` depending on `g + n + d` only
(`SiegelSpace.mul_absLogHeight_thetaNull_le`).

Theta nulls have weight `1 / 2`, so `2 h(y)` is a height for the Hodge class `λ`. Take a variety,
with small equations over `ℤ`, on which `y` behaves like a generic point, and a height `h_K` for its
canonical class. Arakelov's inequality, classically `deg λ ≤ (g / 2) deg Ω¹(log)` on a curve, gives
`(2 - ε) h(y) ≤ (g / 2) h_K + C`; the high power of `2` in `M` lets `ε` pay for the boundary.
Vojta's inequality, in the form `canonicalClassHeightLE_log_rootDiscr` for such a point, gives
`h_K ≤ δ + ε h(y) + C`. For scales, small roots and small relations see the glossary of
`New.Abelian.ThetaBound.Szpiro`.
-/

open NumberField Set Size Vojta

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {F : Type} [Field F] [Algebra F ℂ]
  {L : IntermediateField F ℂ} [NumberField L]

local notation "g" => Fintype.card ι

/-- **Theta bound.** Let the theta nulls of level `largeThetaLevel (g + n)` have their ratios in the
number field `L`, of degree `d`. Nearly twice their height, namely `2 - 1 / (n + 1)` times it, is at
most `g / 2` times the log root discriminant of `L`, plus the constant `𝒮 (𝒮 (g + n + d + 60))`.
Here `𝒮 s = ack 5 s`, with `ack` Ackermann's function. -/
theorem SiegelSpace.mul_absLogHeight_thetaNull_le {τ : SiegelSpace ι}
    (rational : HasRatiosIn L (τ.thetaNull (largeThetaLevel (g + n)))) :
    (2 - 1 / (n + 1 : ℝ)) * absLogHeight (τ.thetaNull (largeThetaLevel (g + n))) ≤
      g / 2 * Real.log (rootDiscr L) + 𝒮 (𝒮 (g + n + Module.finrank ℚ L + 60)) := by
  -- Pass to a chart `y a = 1`. At some index `t` the point is a small root over coordinates `e`
  -- that have no relation of the far larger size `𝒮 (t + 1330)`; Arakelov's inequality asks for
  -- this margin. It gives `(8 n + 5) h ≤ 2 g (n + 1) h_K + C`. Insert Vojta's bound for `h_K`; its
  -- term `h / B` costs at most one `h`, which leaves `8 n + 4`.
  set M := largeThetaLevel (g + n)
  set s := g + n + Module.finrank ℚ L
  obtain ⟨y, a, ha, above⟩ := rational.exists_proportional (τ.thetaNull_ne_zero dvd_rfl)
  rw [above.absLogHeight_eq_of_comp]
  set h := absLogHeight y
  set δ := Real.log (rootDiscr L)
  -- The index `s + 20` bounds the number of theta nulls.
  have data_le : g + n + Module.finrank ℚ L ≤ 𝒮 s := 𝒮.strictMono.le_apply
  have M_le : M ≤ 𝒮 (s + 9) := largeThetaLevel_le_growthScale absorbs_id (le_self_add.trans data_le)
  have card : Fintype.card (ThetaChar ι M) ≤ 𝒮 (s + 20) :=
    card_thetaChar_le absorbs_id (by small) (by small)
  -- Drop coordinates of `y` as long as they have a small relation; each drop raises the index by
  -- `1330`. The coordinates `e` remain.
  obtain ⟨t, ⟨lower : s + 20 ≤ t, upper : t ≤ s + 20 + 1330 * Fintype.card _⟩, m, e, -,
      root : ∀ c, y c ∈ smallPolyRoots (𝒮 t) (∅ ∪ range (y ∘ e)),
      free : ¬HasSmallRelation (𝒮 (t + 1330)) ∅ (y ∘ e)⟩ :=
    exists_comp_not_hasSmallRelation 𝒮.mono (𝒮.one_le _) (fun _ ↦ ∅) y 1330
      (Fintype.card (ThetaChar ι M))
  -- The later index `t` also bounds the degree of `L` and the level.
  have raise {b} (le : b ≤ 𝒮 (s + 20)) : b ≤ 𝒮 t := 𝒮.le_size_of_level_le le lower
  have degree_le : Module.finrank ℚ L ≤ 𝒮 t := raise (by small)
  have level_le : M ≤ 𝒮 t := raise (by small)
  -- So `y` behaves like a generic point of the variety that its small equations define. Vojta's
  -- inequality bounds the height for its canonical class: `h_K ≤ δ + (h + C₁) / B`, with `B` large.
  -- The terms `B`, `C₁` and `C₂` of the scale are copied from the statements of the two
  -- inequalities.
  let B := 𝒮 (t + 12)
  let C₁ := 𝒮 (t + 1330)
  have vojta : CanonicalClassHeightLE y ∅ B (δ + (h + C₁) / B) e :=
    canonicalClassHeightLE_log_rootDiscr ha (raise card) degree_le (by simpa using root) (by omega)
      free
  -- Arakelov's inequality bounds `h` by `h_K`, as `y` is the vector of theta nulls of `τ`. The
  -- equations have integer coefficients only, so `1` bounds the heights of the other constants.
  let w : ℝ := 2 * g * (n + 1)
  let C₂ := 𝒮 (t + 981)
  have arakelov : (8 * n + 5) * h ≤ w * (δ + (h + C₁) / B) + C₂ * 1 :=
    vojta.mul_absLogHeight_le dvd_rfl ⟨τ, trivial, above⟩ ha level_le
      (one_le := le_rfl) (low := empty_subset _) root free
  -- The factor `w / B` is at most `1`, and the constants add up to at most `C`. Here `𝒮` is applied
  -- twice, as the index `t` is only bounded by a term of the scale.
  have w_le : w ≤ B := 𝒮.le_cast_size_of_level_le (s := s + 20) (by small) (by lia)
  have nonneg : 0 ≤ h := absLogHeight_nonneg y
  have absorbed : w * ((h + C₁) / B) ≤ h + C₁ := by
    grw [w_le, mul_div_cancel₀ _ (𝒮.cast_pos _).ne']
  set C : ℝ := ↑(𝒮 (𝒮 (s + 60)))
  have index_le : t + 1331 ≤ 𝒮 (s + 60) := by
    grw [upper]
    small
  have error_le : C₁ + C₂ ≤ C := 𝒮.le_cast_size_of_level_le (by small) index_le
  have total : (8 * n + 4) * h ≤ w * δ + C := by linear_combination arakelov + absorbed + error_le
  -- Divide by `4 (n + 1) ≥ 1`.
  calc _ = (8 * n + 4) * h / (4 * (n + 1)) := by field
    _ ≤ (w * δ + C) / (4 * (n + 1)) := by gcongr
    _ = g / 2 * δ + C / (4 * (n + 1)) := by field [w]
    _ ≤ _ := by grw [div_le_self (a := C) (by positivity) (by norm_cast; lia)]

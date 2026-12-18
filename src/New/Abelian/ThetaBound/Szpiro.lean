import Lib.Theta.Height.ArakelovInequality
import New.Vojta.Inequality.Projective

/-!
# An inequality of Szpiro type for theta nulls

This file proves the cruder of the two bounds in step 14 (*Theta bound*) of the overview: the theta
height of a principally polarised abelian variety is bounded by the degree and the discriminant of
the field of its theta constants. Let `τ` be a `g × g` period matrix, `y` its theta nulls of the
least large level (see the glossary), and `h = h(y)` their absolute logarithmic height. If the
projective point `y` is defined over a number field of degree `d` and discriminant `D`, then
`h ≤ C ((1 + log d) ^ C + log |D| / d)` with `C` depending on `g` only
(`Siegel.absLogHeight_thetaNull_le_degreeDiscrError`). This has the shape of Szpiro's conjecture,
with `D` in place of the conductor and a large slope `C`; other files call it *Szpiro's inequality*
or *Szpiro's bound*. No bad primes occur, as level structures ramify there. For an elliptic curve
over `ℚ` with minimal discriminant `Δ` and multiplicative reduction at `p ∤ M`, the field of the
`M`-torsion ramifies at `p` unless `M ∣ ord_p Δ`, and the exceptions have `∑ log p ≤ log |Δ| / M`.

Suppose that `h` is larger. Then there is room for a height `H` above the error term in brackets and
far below `h`; allow the numbers of height at most `H` as constants. As long as the coordinates of
`y` have a small relation, drop one of them. In the end `m` coordinates have no relation even of a
far larger size, and the others are small roots over them (`exists_comp_not_hasSmallRelation`). So
`y` behaves like a generic point of the `m`-fold that its small equations define. Let `h_K` be the
height of `y` for the canonical class `K` of this variety. The short tangent theorem (step 9) gives
`h_K ≤ ε h` (`canonicalClassHeightLE_of_not_hasSmallRelation`); no discriminant appears, because the
error term is below `H`. Arakelov's inequality says that the Hodge class `λ` is at most about
`(g / 2) K`. As `2 h` is a height for `λ`, this would read `8 h ≤ 2 g h_K`. The boundary of Siegel
space costs one `h` at a large level, and the passage from degrees on curves to heights costs two,
so `5 h ≤ 2 g h_K + C H` (`CanonicalClassHeightLE.mul_absLogHeight_le`). Take `2 g ε ≤ 1`. As `H` is
far below `h`, also `C H ≤ h`, so `5 h ≤ 2 h`, which is absurd for `h > 0`.

The bound is used for torsion points (`SiegelVariety.Bounds`) and for the Lang–Silverman inequality
(folder `LangSilverman`). Read `ThetaBound.Main` next: its *theta bound* has the slope `g / 2 + ε`
for `2 h`, with an additive constant depending on `d`. It gives the generalised Szpiro conjecture,
with bad primes and for the stable height, in `FaltingsHeight.Main`.

## Glossary

* *theta nulls* of level `M` (`SiegelSpace.thetaNull`): the theta constants `θ(τ; c / M; 0)`, where
  `c` runs through `(ℤ/M)^{2g}` (`ThetaChar`).
* *large level*: a multiple of `largeThetaLevel g = 6 ^ (32 (g + 2)²)`. The theta nulls of such
  a level immerse Siegel space in projective space.
* *ratios in `S`* (`HasRatiosIn`): all quotients of two coordinates lie in `S`. For a field `S` the
  projective point is defined over `S`.
* *error term* (`degreeDiscrError L B`): the number `(1 + log d) ^ B + log |D| / d`, where the field
  `L` has degree `d` and discriminant `D`.
* *scale* (`GrowthScale`): the increasing sequence of bounds `𝒮 s = ack 5 s`, where `ack` is
  Ackermann's function. A constant is recorded by its *index* `s` (called level in
  `Lib.Growth.Scale`), and an offset as in `𝒮 (s + 50)` only counts operations: one index pays for
  a power `𝒮 s ^ 𝒮 s`, and even for a tower of `𝒮 s` twos (`absorbs_ack`).

The last two entries occur only in the proofs, here and in `ThetaBound.Main`.

* *small root* at the index `s` (`smallPolyRoots`): a number that is algebraic over given constants,
  by an equation of *size* `𝒮 s`, that is, of degree at most `𝒮 s` and with integer coefficients of
  `ℓ¹`-norm at most `2 ^ 𝒮 s`. A *small relation* (`HasSmallRelation`) is an equation of this kind
  in several numbers.
* *height for the canonical class* (`CanonicalClassHeightLE`, in `Lib.Height.TangentSpace`): on an
  `m`-fold through `y`, the number `h_K = h(J) - 2 m h(y)`, where `J` lists the `m × m` minors of
  the forms `y_a dy_b - y_b dy_a` on `m` independent tangent vectors. The predicate says `h_K ≤ A`.
-/

open NumberField Set Size Vojta

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "g" => Fintype.card ι

/-- **An inequality of Szpiro type for theta nulls.** Let the number field `L ⊆ ℂ`, of degree `d`
and discriminant `D`, contain the ratios of the theta nulls of level `largeThetaLevel g`. Their
height is at most `b` times the error term `degreeDiscrError L b = (1 + log d) ^ b + log |D| / d`,
where `b = 𝒮 (𝒮 (g + 80))`, with `𝒮 s = ack 5 s`, depends on the dimension `g` alone. The
discriminant of `L` plays the part of the conductor in Szpiro's conjecture. -/
theorem Siegel.absLogHeight_thetaNull_le_degreeDiscrError {τ : SiegelSpace ι}
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (ratios : HasRatiosIn L (τ.thetaNull (largeThetaLevel g))) :
    absLogHeight (τ.thetaNull (largeThetaLevel g)) ≤
      𝒮 (𝒮 (g + 80)) * degreeDiscrError L (𝒮 (𝒮 (g + 80))) := by
  -- The index `g + 9` bounds `g` and the level `M`. Each coordinate may have to be dropped, at the
  -- cost of a fixed number of indices; so the indices that occur are only bounded by
  -- `u = 𝒮 (g + 80)`, and the constants by `b = 𝒮 u`.
  set M := largeThetaLevel g
  set u := 𝒮 (g + 80)
  set b := 𝒮 u
  have g_le : g ≤ 𝒮 g := 𝒮.strictMono.le_apply
  have M_le : M ≤ 𝒮 (g + 9) := largeThetaLevel_le_growthScale absorbs_id g_le
  -- Pass to a chart `y a = 1`, and suppose that the height `h` is larger. At the index `t ≤ u`
  -- allow as constants the set `S t` of numbers of height at most `H t = h / 𝒮 (u - t)`; these
  -- thresholds grow with `t`.
  obtain ⟨y, a, ha, above⟩ := ratios.exists_proportional (τ.thetaNull_ne_zero dvd_rfl)
  by_contra! high
  rw [above.absLogHeight_eq_of_comp] at high
  set h := absLogHeight y
  have error_pos : 0 < degreeDiscrError L b := one_pos.trans_le (one_le_degreeDiscrError ..)
  have pos : 0 < h := high.trans_le' (by positivity)
  let H (t) := h / 𝒮 (u - t)
  let S (t) := numbersOfHeightLE L (H t)
  have S_mono : Monotone S := fun _ _ le _ low ↦ low.trans <|
    div_le_div_of_nonneg_left pos.le (𝒮.cast_pos _) (mod_cast 𝒮.mono (Nat.sub_le_sub_left le u))
  -- At some index `t` the point is a small root over `S t` and coordinates `e` that have no small
  -- relation over the larger set `S (t + 1330)`; Arakelov's inequality asks for this margin.
  obtain ⟨t, ⟨lower, upper⟩, m, e, -, root, free⟩ :=
    exists_comp_not_hasSmallRelation 𝒮.mono (𝒮.one_le (g + 40)) S y 1330
      (Fintype.card (ThetaChar ι M)) (mono := S_mono)
  have card : Fintype.card (ThetaChar ι M) ≤ 𝒮 (g + 40) :=
    card_thetaChar_le absorbs_id (by small) (by small)
  have room : 2 * (t + 1330) ≤ u := by grw [upper]; small
  have raise {i} (le : i ≤ 𝒮 (g + 40)) : i ≤ 𝒮 t := 𝒮.le_size_of_level_le le lower
  -- The height `H t` lies above the error term and far below `h`.
  let r := u - (t + 1330)
  have le_b (i) : 𝒮 (u - i) ≤ b := 𝒮.mono (u.sub_le i)
  have error : degreeDiscrError L (𝒮 r) ≤ H t := by
    grw [le_div_iff₀' (𝒮.cast_pos _), mul_degreeDiscrError_mono (le_b _) (le_b _), high]
  have one_le : 1 ≤ H t := (one_le_degreeDiscrError ..).trans error
  have below {i} (le : i ≤ u - t) : 𝒮 i * H t ≤ h := by
    grw [𝒮.mono le, mul_div_cancel₀ _ (𝒮.cast_pos _).ne']
  -- The short tangent theorem bounds `h_K` by a small fraction `2 η` of `h`. Insert this in
  -- Arakelov's inequality, which for `n = 0` has the factors `5` and `2 g`.
  let η := h / 𝒮 (t + 12)
  have vojta : CanonicalClassHeightLE y (S t) (𝒮 (t + 12)) (2 * η) e :=
    canonicalClassHeightLE_of_not_hasSmallRelation ha (raise card)
      (by omega) error (below (by omega))
      root (mt (·.mono (by small) le_rfl) free)
  have arakelov : 5 * h ≤ 2 * g * (2 * η) + 𝒮 (t + 981) * H t := by
    simpa using vojta.mul_absLogHeight_le (n := 0) dvd_rfl ⟨τ, trivial, above⟩ ha
      (raise (by small)) one_le subset_rfl root (mt (·.mono le_rfl (S_mono le_self_add)) free)
  -- The two terms on the right are at most `h`.
  replace g_le : g ≤ 𝒮 t := raise (by small)
  have first : 2 * g * (2 * η) ≤ h := by
    grw [← mul_assoc, show (2 * g * 2 : ℝ) ≤ 𝒮 (t + 12) by small,
      mul_div_cancel₀ _ (𝒮.cast_pos _).ne']
  have second : 𝒮 (t + 981) * H t ≤ h := below (by lia)
  have less : 5 * h ≤ 2 * h := by linarith
  linarith
